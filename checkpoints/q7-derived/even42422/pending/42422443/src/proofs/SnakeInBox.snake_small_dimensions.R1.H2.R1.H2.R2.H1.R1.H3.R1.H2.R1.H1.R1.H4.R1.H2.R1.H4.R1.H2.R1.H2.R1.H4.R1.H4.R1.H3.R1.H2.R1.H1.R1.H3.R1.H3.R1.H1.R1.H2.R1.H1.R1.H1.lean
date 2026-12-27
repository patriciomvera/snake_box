import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 8560181039900245147660) (lf 57349)) (node (lf 846763051944411276) (lf 1116999922454822970) (lf 1098993765584617528) (lf 846763051944411276)) (node (lf 98531217821735768159698950) (lf 1135023662652096552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 882810541734133802) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9740061023700435124228) (lf 3490135) (lf 882786896999645204) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 9664036880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223439) (lf 9298239972726016966702) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389081661512728588) (lf 107212047712272) (lf 9002956954059747770404) (lf 10035389081661512728588)) (node (lf 133603213598867) (lf 7084387477402337886232) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650899) (lf 138552827412566) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284712) (lf 6272559592575707807752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838921751) (lf 105564055535656) (lf 16375513144) (lf 5838921751)) (node (lf 35738222026797) (lf 131951865233436) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1098983321835044876) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 9002956938666584981512) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3359031) (lf 1044912086343974924) (lf 1597579)) (node (lf 1269911) (lf 16644595832) (lf 1044938474891575356) (lf 1269911)) (node (lf 1053962173398212802) (lf 12214255660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 14966931530) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3514795) (lf 1044916484390486036) (lf 5033385995)) (node (lf 57727112224777) (lf 136349106503696) (lf 57727112224777) (lf 57727112224777)) (node (lf 131955422773392) (lf 9298113876334496874550) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 122608834936902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 981874338628845584) (lf 11140825126) (lf 1204243)) (node (lf 134153036398740) (lf 8855364980474223640600) (lf 134153036398740) (lf 134153036398740)) (node (lf 123159665344664) (lf 9150593983432754987092) (lf 123159665344664) (lf 123159665344664)) (node (lf 9298289549712696230074) (lf 738665112927502344) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 107214866432044) (lf 114362497499206) (lf 84122774184073)) (node (lf 12953559197) (lf 105557411594280) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 945837291984273428) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 90169349013516) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 7231871355800711905300) (lf 10000343173)) (node (lf 6509830169) (lf 981902379597906006) (lf 1044943972181180486) (lf 6509830169)) (node (lf 7315529797) (lf 13825065004) (lf 7315529797) (lf 7315529797)) (node (lf 7584210991) (lf 16376127604) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263557) (lf 3506545) (lf 765702102780821540) (lf 1946263557)) (node (lf 33538124898317) (lf 9297861658262689251352) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 9298239979323086733370) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549845) (lf 122609506025552) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 9003056034351061729318) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 981870486713860124) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126021967331868826) (lf 1004393985495842824) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140754468946108) (lf 111059801817096) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698127515) (lf 13087653934) (lf 14093615186) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 864791188308672552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1004410480049553444) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 765688906225369100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79187223900077411688054791) (lf 3490125) (lf 127553281785876) (lf 79187223900077411688054791)) (node (lf 319523) (lf 7084234350616960499728) (lf 114356457799760) (lf 319523)) (node (lf 43435743043599) (lf 1117024657037197356) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991999184976) (lf 122609640030264) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 3416479) (lf 1044925280483213348) (lf 9731956875)) (node (lf 131403384971407) (lf 1080947480969183256) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 9298276011418640646208) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 5460866824533992112136) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 878304192388087836) (lf 93465736871978) (lf 86321931657349)) (node (lf 94905178124558541550600218) (lf 9297978754052024352796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402717) (lf 74773166784520) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 7674728314962298044424) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 981884785264377910) (lf 909834881834975288) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 1080969471201902632) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 12819152934) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 909804095509299212) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 909804096717406220) (lf 77978150488493595035746308)) (node (lf 270351) (lf 1008911880586788928) (lf 127550597431352) (lf 270351)) (node (lf 1035945575865442498) (lf 1135026961187029032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004648) (lf 1098983323848310826) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 84122371432583) (lf 3490139) (lf 891794097328144404) (lf 84122371432583)) (node (lf 1035927981531652258) (lf 1080943082922672144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750412305) (lf 105565330604086) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 107764958199876) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 1044925280752042020) (lf 114908697059469)) (node (lf 16443220147) (lf 105563317338136) (lf 16443220147) (lf 16443220147)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 116561319460904) (lf 115461338054716) (lf 14429659287)) (node (lf 68723570860077) (lf 8265096193911231774748) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 765693306889125908) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969217) (lf 1044909887589253128) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3359035) (lf 9003056020057410568204) (lf 1089541)) (node (lf 1237135) (lf 981897981551394894) (lf 7748542345840383574084) (lf 1237135)) (node (lf 8634058124478159274122) (lf 864793387331960876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 14094426194) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3260771) (lf 1098959680724369428) (lf 11476770955)) (node (lf 32438747504683) (lf 8855391997673941401616) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 9298239977124063477814) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 945866978798223434) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 882796790993584166) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9298167903037351002136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475966616) (lf 9150666047623862812768) (lf 136354475966616) (lf 136354475966616)) (node (lf 68727329235005) (lf 7231871349203642138632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805780629) (lf 113262784528428) (lf 134153707094086) (lf 10805780629)) (node (lf 1135012671898730652) (lf 117653515894824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 81371108990996) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7674584201973245181964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 9002758786880050085908) (lf 11074117765)) (node (lf 10805813401) (lf 1008926176385433690) (lf 936859780415881290) (lf 10805813401)) (node (lf 7315529741) (lf 16107044908) (lf 7315529741) (lf 7315529741)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 3309941) (lf 103365099356196) (lf 702640716170477700)) (node (lf 59927477723173) (lf 864774695634141208) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 117660629778496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 115461539594322) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 981891931351760920) (lf 107763548586026) (lf 15944596496389)) (node (lf 66524816023593) (lf 1134992876326158364) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321755) (lf 14966390792) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 127552476479496) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 981891932828155950) (lf 15570108508) (lf 14698111115)) (node (lf 106115624304800) (lf 1008906378532012072) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693605) (lf 936838888822538276) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 103363488743436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 846758097833099284) (lf 13355786375)) (node (lf 1368227) (lf 85771570872336) (lf 1098992666073202768) (lf 1368227)) (node (lf 114912858300615) (lf 105564793733166) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 7248535608) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222795) (lf 3359103) (lf 846766897147379748) (lf 11745222795)) (node (lf 1071961176664227982) (lf 7084333434206809341976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 123159127523406) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515496) (lf 76974940848136) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108257235077) (lf 954870333855924252) (lf 114361155321906) (lf 117108257235077)) (node (lf 103916399583387) (lf 9150422815860589019164) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 1004392886252634124) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 7453376393276635529224) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 1044942872669356088) (lf 85837127663781805736230924)) (node (lf 125908377182341) (lf 14227767336) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 1098955282677432332) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 7748569336651822268428) (lf 1335429)) (node (lf 188431) (lf 14228676692) (lf 882808887232200764) (lf 188431)) (node (lf 8486466157489704943750) (lf 1135043453861691432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 12819333180) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 79174032212100) (lf 3293533) (lf 9002920916466635718676) (lf 79174032212100)) (node (lf 31338833174565) (lf 105562780467216) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 9150449851752004452406) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 864780748316999696) (lf 6936741474914936373286) (lf 114909770817677)) (node (lf 12684927125) (lf 9298023787849274884120) (lf 12684927125) (lf 12684927125)) (node (lf 16711950551) (lf 138554572243056) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 666607517815701512) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 131952334995496) (lf 134153036005436) (lf 14429642887)) (node (lf 68723839311901) (lf 9298140883638609985564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564843680) (lf 801722103908155412) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050849) (lf 7305577262904345001996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 945863680062013508) (lf 8191210140627507527822)) (node (lf 5436432397) (lf 1135009369000722476) (lf 5436432397) (lf 5436432397)) (node (lf 8389501035) (lf 778332) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476885643) (lf 3211625) (lf 7231871364596804927524) (lf 11476885643)) (node (lf 837765199679471754) (lf 6420169582758764707864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 9150449853951027707962) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 111057922941002) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 8560172046994641551398) (lf 10403094675)) (node (lf 855784546461073558) (lf 85764860084252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 107764958093380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 9002758780282980319240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 119857706909740) (lf 127556905664586) (lf 1269787)) (node (lf 516151) (lf 136347495268392) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 12819136548) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 9002749775282748817420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 9932570644) (lf 13221798021)) (node (lf 10805780625) (lf 1080987066810892384) (lf 1098989367538188362) (lf 10805780625)) (node (lf 7315628045) (lf 1080977167783411756) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 122607492628530) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771370446980) (lf 3424633) (lf 114360215797796) (lf 85771370446980)) (node (lf 11068532865973856010252) (lf 1080947480969150488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327672045651) (lf 136352327729216) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 127550328922204) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 1135014318682636312) (lf 11409260586) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 1008892084880769052) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605909) (lf 1004410478170505224) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 882780298319167496) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 134155988795496) (lf 15944730714125)) (node (lf 140750441922720) (lf 12482723880) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 90166329573412) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 114358605185036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 81371108671508) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 819734300642836496) (lf 127550597431388) (lf 88255274378863047984037892)) (node (lf 114912858267791) (lf 123156980039726) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 1099000917242314812) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892968591) (lf 3473791) (lf 882795694166409252) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 6863008534118911098904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 117661971955796) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710125199416) (lf 7453115184498247565320) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408773) (lf 1080971123422527516) (lf 13153894456) (lf 14295408773)) (node (lf 138001260109979) (lf 8265006121918684200988) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1004400582834143244) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8560199052099731406856) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 927843788759089210) (lf 108858899480632) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 16107044904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 846753701934104588) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 9002947933666353479692) (lf 1335431)) (node (lf 1319063) (lf 15033172035) (lf 909830486070214716) (lf 1319063)) (node (lf 7181393995) (lf 954858784151683116) (lf 7181393995) (lf 7181393995)) (node (lf 136355549880548) (lf 13289119814) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 2885787659) (lf 3408225) (lf 936830093601931284) (lf 2885787659)) (node (lf 57728185999399) (lf 117657408552976) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 136351656640566) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 936828446616682632) (lf 927831143100301328) (lf 103365233573926) (lf 936828446616682632)) (node (lf 103366039732372) (lf 123155503644696) (lf 103366039732372) (lf 103366039732372)) (node (lf 15101239449) (lf 8265105228598277226574) (lf 15101239449) (lf 15101239449)) (node (lf 16846315707) (lf 90169080578056) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301653) (lf 107214061027372) (lf 13154091076) (lf 31337759301653)) (node (lf 106115557187741) (lf 9298239962830412316700) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 891794096455729172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 8559955859918876213260) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 8560027921910960783380) (lf 2483200005)) (node (lf 4362346525) (lf 1008922877850550356) (lf 1098986069003305028) (lf 4362346525)) (node (lf 7315628107) (lf 1008911876090232876) (lf 7315628107) (lf 7315628107)) (node (lf 7584194605) (lf 15571083368) (lf 7584194605) (lf 7584194605))) (node (node (lf 1946263563) (lf 3375473) (lf 93469494558756) (lf 1946263563)) (node (lf 8633913991695749628042) (lf 85772107743256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 136351925076026) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 945870277333106768) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 878297595049787416) (lf 9002956955159259398182) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 10469310492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 666607518017028104) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 97865662087176) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 138549404860460) (lf 13959397456) (lf 6107389979)) (node (lf 1564855) (lf 954858784151683112) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 90166329278500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457287) (lf 8560036924712169029644) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 111060607123476) (lf 4764803079)) (node (lf 15100813457) (lf 1135030264486920288) (lf 8560235120479169036368) (lf 15100813457)) (node (lf 1695823) (lf 1135023662652096556) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 122608700391480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3187075) (lf 11006738468) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 837753097467297816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 9298113881832055013440) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 134155384815708) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 878297595318222876) (lf 846770192461004842) (lf 10268876947)) (node (lf 32439015923739) (lf 7084369465202851627036) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 945830694914506760) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 1098953083654176776) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 12215148598) (lf 945859281344233528) (lf 51129237020685)) (node (lf 614467) (lf 1135009369000722472) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 105014367191076) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 9396125708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541129293831) (lf 3359063) (lf 7674692292762348781588) (lf 22541129293831)) (node (lf 1368103) (lf 1008885487810969616) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 8265096203806836424750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 1004413780731969604) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 909817290856939556) (lf 44531361882121)) (node (lf 12550824083) (lf 8264961083723387158552) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 136353669906516) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 630578721870413832) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910023) (lf 13086588968) (lf 14093533240) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 113260167282716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1004413776973873164) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 936823496532164616) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 981891933633462330) (lf 114355383959608) (lf 6936696433977169445004)) (node (lf 12027736550504854511682) (lf 1008919572671741992) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 91266713640998) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 882782498953134092) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 891789699281633292) (lf 155653)) (node (lf 846764701413179532) (lf 1135014320964337722) (lf 127550328897592) (lf 846764701413179532)) (node (lf 127008023109831) (lf 1008923970718318632) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 882798991828877354) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9740061028098481635332) (lf 3359067) (lf 8560172037099036901396) (lf 9740061028098481635332)) (node (lf 100617059360903) (lf 927820693310373904) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965263) (lf 9298276001523035996206) (lf 7583965263) (lf 7583965263)) (node (lf 7986896947) (lf 107758515617860) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389081661512728584) (lf 89619861700624) (lf 1044925280483508260) (lf 10035389081661512728584)) (node (lf 8929061901273685835922) (lf 102264782405656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 123159932829786) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 81372987424776) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 1335336) (lf 107764756545596) (lf 10268893331)) (node (lf 35738222026781) (lf 136349911810076) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695248) (lf 738671709124853780) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034785) (lf 1044909887320719368) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3424567) (lf 76973062455308) (lf 1335443)) (node (lf 1269903) (lf 16913031292) (lf 1098981670956924988) (lf 1269903)) (node (lf 981897982089117834) (lf 954863182198259756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 13959299135) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3539297) (lf 81371108966420) (lf 5033517067)) (node (lf 57728185999369) (lf 138548129792016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 8855446061760190873654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936103172250681428) (lf 1098987173548294214) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1543675923) (lf 981891930814890000) (lf 127554489745446) (lf 1543675923)) (node (lf 1499191) (lf 9150539907251877609496) (lf 1499191) (lf 1499191)) (node (lf 1117015867253227672) (lf 9298167936022699835476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2072701) (lf 9002749773083725561864) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 105564055535660) (lf 13288308806) (lf 10268893333)) (node (lf 16980123837) (lf 360488) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 81370236551188) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7231862344203410636812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7748380189865518874644) (lf 11074084997)) (node (lf 4362346513) (lf 1008923977362178134) (lf 108858899660870) (lf 4362346513)) (node (lf 5436383245) (lf 14227767340) (lf 5436383245) (lf 5436383245)) (node (lf 7449927727) (lf 16375513183) (lf 7449927727) (lf 7449927727))) (node (node (lf 3020136461) (lf 3539313) (lf 8560054952304818077732) (lf 3020136461)) (node (lf 59927477723179) (lf 83565836828696) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056162730178) (lf 9298276008120105762874) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 115455097012306) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 10939990040) (lf 97867943788586) (lf 1220629)) (node (lf 66524279136297) (lf 1008892084880736284) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331803290) (lf 860280996443275272) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105000128700) (lf 114358336749576) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627475) (lf 927848737299611694) (lf 127557442535506) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 12214255656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 891802892548751396) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 7305676342096147333132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 9932996628) (lf 9597689991)) (node (lf 352291) (lf 83572547584016) (lf 1098992666073071696) (lf 352291)) (node (lf 61028197523471) (lf 1135043453861691436) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323242088) (lf 6376095800) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 3441021) (lf 90167201693732) (lf 9731956871)) (node (lf 855780147877691534) (lf 1116976278525018136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916741) (lf 116562057658446) (lf 14295916741) (lf 14295916741)) (node (lf 66528440295481) (lf 6051162634893771505672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537345173) (lf 864780749122306076) (lf 1044928579286925354) (lf 10537345173)) (node (lf 103916399648939) (lf 102265050841116) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321693) (lf 1044909887320743944) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 882780299929878536) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 981891933365026870) (lf 936856480001851448) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 1116998268757737512) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 14966636582) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 936825693676175372) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 8560199054298754662412) (lf 1106053)) (node (lf 778273) (lf 1116999922857476160) (lf 1099005860212703288) (lf 778273)) (node (lf 963883583311200390) (lf 1080987063388209192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803303) (lf 12819251250) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84122371432581) (lf 3539291) (lf 9002902902068126203924) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 1116971880478507024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434513) (lf 7822284278442500816950) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 107759388057668) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 878301992559493136) (lf 9003056033251550101540) (lf 114908697059465)) (node (lf 12013838485) (lf 8265006119719660945432) (lf 12013838485) (lf 12013838485)) (node (lf 15101255893) (lf 136354475212896) (lf 15101255893) (lf 15101255893)) (node (lf 8255332411) (lf 7305577260705321746440) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 119857706909736) (lf 12617220156) (lf 12282159251)) (node (lf 68723570860061) (lf 9298113862040845713436) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 12819005460) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657838145) (lf 1098953083654602760) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3391803) (lf 1098955282677858316) (lf 872488965)) (node (lf 1564823) (lf 1008919577168183374) (lf 909834884116725828) (lf 1564823)) (node (lf 5436432453) (lf 12482723884) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 14093639762) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3309923) (lf 6272640672762163413028) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 9150593946049359642640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 105565599039546) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 111057050501194) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 1080971122617221136) (lf 91266713321510) (lf 5570256915)) (node (lf 100617327796375) (lf 9150666008041444212760) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 747672311108517896) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876937) (lf 116561319460908) (lf 114362765934666) (lf 10268876937)) (node (lf 1564735) (lf 119852807585832) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 122605479493652) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 738667310877016076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 93468420816916) (lf 13221601413)) (node (lf 10805813393) (lf 1080983770423492698) (lf 945866978596896842) (lf 10805813393)) (node (lf 7315628101) (lf 16643981356) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3342709) (lf 107763145932836) (lf 702640716170477700)) (node (lf 59926403915789) (lf 10200875032) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 119859653066816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 115455969452114) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 1008895936929988632) (lf 108863060230186) (lf 46731190542357)) (node (lf 66524816023577) (lf 819740897712635932) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 74773166489608) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 9127690248) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 884828) (lf 14698373275)) (node (lf 140750441922748) (lf 1116992771199516712) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 945846088077295652) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 107761535320076) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 882786895388934164) (lf 11208351879)) (node (lf 1400995) (lf 7822122127965194256400) (lf 1044950569250947154) (lf 1400995)) (node (lf 131405666967755) (lf 9150449847353957941294) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132188991568) (lf 882808887433527356) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892706443) (lf 3383707) (lf 7453367401470543560740) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416773) (lf 131955220676686) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 630578718380752904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295441557) (lf 963877533110681628) (lf 127555295051826) (lf 14295441557)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 1004393985764278284) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 891787499184635912) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 107759387836472) (lf 86322065875085)) (node (lf 125358554259650) (lf 14362001448) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577798375) (lf 1004411579695415334) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 7231970430594467725324) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 936825694481678348) (lf 1597573)) (node (lf 778255) (lf 14362894422) (lf 882808888305942588) (lf 778255)) (node (lf 1663051) (lf 837765192095219756) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 13154902084) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83572078723204) (lf 3342685) (lf 7748569341049868779540) (lf 83572078723204)) (node (lf 22542605918217) (lf 8265006115321614434320) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 9298023804341949300790) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 909835982755938374) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817673) (lf 9663963152) (lf 765703203366191142) (lf 114909770817673)) (node (lf 16443220133) (lf 113259898847256) (lf 16443220133) (lf 16443220133)) (node (lf 15101255833) (lf 138555109113976) (lf 15101255833) (lf 15101255833)) (node (lf 16980599003) (lf 666607518889443336) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 131948912074792) (lf 111063828348996) (lf 14429905047)) (node (lf 68723570745373) (lf 9150593952646429409308) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 81370236256276) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 7453151215494289850380) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3326269) (lf 7453223277486374420500) (lf 1409392645)) (node (lf 1318945) (lf 1135020368882270286) (lf 8560235113882099269700) (lf 1318945)) (node (lf 6241738821) (lf 12885426220) (lf 6241738821) (lf 6241738821)) (node (lf 68726792478765) (lf 1826908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624369291) (lf 3309929) (lf 747687704271306788) (lf 13624369291)) (node (lf 1053944579064422562) (lf 6715317487938654404632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 116560715481146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 122609103372362) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 89620398538776) (lf 9002893904764476096550) (lf 12013707411)) (node (lf 1107989974220161190) (lf 819740897712603164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 134153237332063) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 93467615510536) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 119859854393388) (lf 13556875338) (lf 3959660571)) (node (lf 516143) (lf 138546786959400) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 14966620196) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 103364025614356) (lf 7231862348606289805445)) (node (lf 12953329817) (lf 1080987068958376032) (lf 1044946171472969802) (lf 12953329817)) (node (lf 12249124504285802479684) (lf 1008922871206674476) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040911055) (lf 122607492759602) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771571798148) (lf 3449251) (lf 115459727441956) (lf 85771571798148)) (node (lf 1433647) (lf 1116976278524985368) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 138551351017536) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 12818677852) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 89620666974236) (lf 127554758180906) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1116978477548273692) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 74772965163016) (lf 974959) (lf 974959))) (node (node (lf 33537051025429) (lf 837769597188259894) (lf 16375513196) (lf 33537051025429)) (node (lf 1597507) (lf 954865381221548072) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 122606553104420) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 115458116829196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 1098959680723943444) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 9664004112) (lf 1099005860212703324) (lf 10773348921001831055364)) (node (lf 131405666967695) (lf 131953073193006) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663541480) (lf 891820484734795844) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 9002893903664964468772) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 7084369463003828371480) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 119860995244116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554793) (lf 7674476113383164837896) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7822122132367603810436) (lf 1116999920441557020) (lf 13288128568) (lf 7822122132367603810436)) (node (lf 138001260044443) (lf 8855301932278463594524) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 882782499154460684) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 909801898767892488) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638229) (lf 927848738104918074) (lf 111056849027128) (lf 103914654638229)) (node (lf 1026937276495052932) (lf 16643981352) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 91265841201190) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 846753703007846412) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 945832893736435724) (lf 1597575)) (node (lf 1319055) (lf 15033983072) (lf 936852082760745020) (lf 1319055)) (node (lf 6107521035) (lf 1008901980485435436) (lf 6107521035) (lf 6107521035)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3440993) (lf 9002947938064399990804) (lf 5033271307)) (node (lf 57727112241161) (lf 119856431841296) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353681) (lf 138550679928886) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 108858027245638) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233932) (lf 927848735286345744) (lf 107763280150566) (lf 936836693155233932)) (node (lf 134153036513444) (lf 131951596797976) (lf 134153036513444) (lf 134153036513444)) (node (lf 16711852185) (lf 8265123246295321624660) (lf 16711852185) (lf 16711852185)) (node (lf 16846250203) (lf 7231862342004387381256) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 127556503011396) (lf 31337759285257)) (node (lf 12685107357) (lf 9298275991627431346204) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 666609717912698892) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 738671709997269012) (lf 4630683653)) (node (lf 6509830173) (lf 1080980471888609364) (lf 1044942872938086468) (lf 6509830173)) (node (lf 6241738765) (lf 1080969471201902636) (lf 6241738765) (lf 6241738765)) (node (lf 8389500973) (lf 1564780) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957921293) (lf 3408241) (lf 765702100364902436) (lf 24740957921293)) (node (lf 33538124898341) (lf 8264843990133075312664) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 138550948364346) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 114355585384528) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 1044926379995136038) (lf 12013756563)) (node (lf 35737953558569) (lf 927827290380107804) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 738665112055087112) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468946164) (lf 9127264264) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537361555) (lf 878301994572759086) (lf 127557308317776) (lf 10537361555)) (node (lf 1564847) (lf 1008901980485435432) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1004406082002976804) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 747674511205515276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 114359142055956) (lf 2617368583)) (node (lf 15101075617) (lf 1117024662070427760) (lf 945870278205522000) (lf 15101075617)) (node (lf 44535523139655) (lf 1080987063388209196) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 108858027065400) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3219847) (lf 134151425392676) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 864774695634173976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 9150593972437638709312) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 127550597431391) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 819744752848519196) (lf 882798990016839722) (lf 117108257235091)) (node (lf 94902964506261946789871642) (lf 100066027552796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321749) (lf 1004418174752014344) (lf 6510321749) (lf 6510321749)) (node (lf 2105591) (lf 846751502910849032) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 13087719478) (lf 103360267518008) (lf 51131384569877)) (node (lf 680003) (lf 12885426216) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 90167202013220) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 134149814779916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 7748479269057321205780) (lf 22541666164743)) (node (lf 30239724216359) (lf 1080943082922639376) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 8855392014166615818286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663492304) (lf 936856487451033668) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 909817291930681380) (lf 10035172900632860393480)) (node (lf 16308986035) (lf 8855256894083166552088) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 138552693194836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 9002641686692668473352) (lf 17249018101) (lf 17249018101))) (node (node (lf 3691192343) (lf 107214061027368) (lf 753720) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 116558702215196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 76972190040076) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002947931467330224136) (lf 8658067569) (lf 8658067569))) (node (node (lf 720662262378037388) (lf 1008908582051905594) (lf 114356457701432) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 1008922871206674472) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 122606687453222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 7674755338759085572108) (lf 155655)) (node (lf 270363) (lf 13087801408) (lf 7248511032) (lf 270363)) (node (lf 118211393151111) (lf 1135024762163740712) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 93465736896554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740061028098951421958) (lf 3391835) (lf 882786898073387028) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 954842291477250064) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465169) (lf 7084387493895012302902) (lf 5436465169) (lf 5436465169)) (node (lf 8255332435) (lf 1044942878508122180) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035389081661512712200) (lf 107212047745040) (lf 90167201988644) (lf 10035389081661512712200)) (node (lf 12685041829) (lf 8264979098121896673304) (lf 12685041829) (lf 12685041829)) (node (lf 16577650887) (lf 136354072559706) (lf 16577650887) (lf 16577650887)) (node (lf 8389615731) (lf 6567707497755597504520) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 1597480) (lf 108864268189756) (lf 10268893319)) (node (lf 68723839311931) (lf 138548935098396) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 747678908379611156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034753) (lf 74774039199752) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1098955282677727244) (lf 1597587)) (node (lf 1564827) (lf 954876383787122766) (lf 7453376426261984362564) (lf 1564827)) (node (lf 1053955576127045770) (lf 1008906378532012076) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 13959422032) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3162467) (lf 1044916484659019796) (lf 9597722763)) (node (lf 10920940896786378440712) (lf 7822347307946563190800) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1080987069898670224) (lf 9150593966940080570422) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 11140956198) (lf 1812111379)) (node (lf 31339772796967) (lf 8855446045267516456984) (lf 31339772796967) (lf 31339772796967)) (node (lf 136353804877976) (lf 9298167939321234718810) (lf 136353804877976) (lf 136353804877976)) (node (lf 68727329366109) (lf 91268592222216) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 1335340) (lf 127556637229126) (lf 10268893321)) (node (lf 139101174472861) (lf 113254932512808) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 1044916484390510612) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 747678908178284564) (lf 13221568645)) (node (lf 6509830161) (lf 1080981571400237142) (lf 1044943972449714246) (lf 6509830161)) (node (lf 7315628113) (lf 14630469676) (lf 7315628113) (lf 7315628113)) (node (lf 7449731119) (lf 16376389748) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 3178869) (lf 97867541135396) (lf 86321394720907)) (node (lf 59926403964941) (lf 819738698689347608) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 113262583201856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 122609640112210) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 13087473688) (lf 11408965674) (lf 15944596496403)) (node (lf 66524279136281) (lf 1080949679992406044) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 12818907144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468896956) (lf 115457848393736) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698111123) (lf 954870335063883822) (lf 14093746258) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 954863182198259752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 1004411579561197604) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8560054939110678544396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 134150351650836) (lf 10134560903)) (node (lf 417827) (lf 702640709391581200) (lf 1044949470007853136) (lf 417827)) (node (lf 100949364644900102929465358) (lf 7084369475098456277038) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 127556167467064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745239183) (lf 3506557) (lf 1098968476816965668) (lf 11745239183)) (node (lf 1071961176664260774) (lf 1134990677302935576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 117661569302606) (lf 16443416787) (lf 16443416787)) (node (lf 70926621122665) (lf 6124949611188743929864) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525703317) (lf 13087506460) (lf 11945836594) (lf 117108525703317)) (node (lf 103916399648923) (lf 7822257242551085383708) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 105012488142856) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 882780301003620360) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 1008906383028650038) (lf 945863679390810168) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 1135012667535654952) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 122606687027238) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 1044912086343680012) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 909804097791148044) (lf 1138821)) (node (lf 221207) (lf 13826023502) (lf 134148204101688) (lf 221207)) (node (lf 1035941177349128326) (lf 1135030259721961512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803301) (lf 1564728) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 684626317392527492) (lf 3178845) (lf 909808494763917332) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 95667175669776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096337) (lf 8265006136212335362102) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 122608700719172) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 837759150552727568) (lf 1098968476817391652) (lf 88520417976457)) (node (lf 16443138213) (lf 8855301930079440338968) (lf 16443138213) (lf 16443138213)) (node (lf 16711868629) (lf 138553498501216) (lf 16711868629) (lf 16711868629)) (node (lf 8255135803) (lf 7453151213295266594824) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 123156241842216) (lf 127555966140476) (lf 14429642899)) (node (lf 35738221912093) (lf 9298122869240100470812) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821457) (lf 9932890132) (lf 17248821457) (lf 17248821457)) (node (lf 17249050873) (lf 6051198665889813790732) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 6125057704176870785044) (lf 1409359877)) (node (lf 1826967) (lf 1008919579315667022) (lf 936856480807256132) (lf 1826967)) (node (lf 6241787979) (lf 954865381221548076) (lf 6241787979) (lf 6241787979)) (node (lf 1126030764498567338) (lf 14966997074) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476787339) (lf 3342691) (lf 91270471270436) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 702645107438092312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 7822284280641524072506) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114419) (lf 122609103241290) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 1116999919636250640) (lf 1098969576328593446) (lf 5570453523)) (node (lf 135801968418983) (lf 9298239960631389061144) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 9298276029010826690656) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 8560036922513145774088) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805780617) (lf 117658683621420) (lf 115462277578826) (lf 10805780617)) (node (lf 532543) (lf 123151745122344) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1099000914557960212) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 8560027917512914272268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 6936741465019331723284) (lf 11074183301)) (node (lf 12953329821) (lf 1117012567442522202) (lf 945866979670638666) (lf 12953329821)) (node (lf 6241689613) (lf 16912449580) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 936846585403932722) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 3252619) (lf 108862657576996) (lf 79174300680324)) (node (lf 59927477723149) (lf 954846689523728408) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 123158187999296) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 122609640243282) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 1080971123154092056) (lf 111062083518506) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 10469343260) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 1004406080123928584) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 134149546344456) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 16375513180) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 1135007169977434152) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 1004418176631062564) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 108861046964236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 945837291111645204) (lf 13355835527)) (node (lf 1466531) (lf 9150287701274697891856) (lf 115455969427538) (lf 1466531)) (node (lf 114912858300559) (lf 113261375242286) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074449) (lf 122608163717180) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 3408255) (lf 7748515306650433257508) (lf 11745222791)) (node (lf 1466419) (lf 9150368770466037219352) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 136353267253326) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164280) (lf 6936606350433440595976) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 11946262578) (lf 10537312389)) (node (lf 102816351084699) (lf 105563585773596) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 12818939916) (lf 8389369885) (lf 8389369885)) (node (lf 2023647) (lf 891787500258377736) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186389) (lf 864793393975787578) (lf 1098986069003108408) (lf 103914386186389)) (node (lf 116561454579844) (lf 14630469672) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 1004413778718703654) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 7453331359479384997900) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 8560226075896518934540) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 14631329882) (lf 891816087560699964) (lf 86441664369572614215221262)) (node (lf 6107553867) (lf 864786790262095916) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093924) (lf 13154115652) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83572548509830) (lf 3318163) (lf 936830092528189460) (lf 83572548509830)) (node (lf 57727112241189) (lf 113259361976336) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353743) (lf 116560447045686) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880243) (lf 936857580520210502) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 10939924496) (lf 97867675353126) (lf 720655664502898824)) (node (lf 16443220117) (lf 116558433779736) (lf 16443220117) (lf 16443220117)) (node (lf 16711868569) (lf 8265096221399022469198) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 9002677715489687502856) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 138549404860456) (lf 114362363281476) (lf 1253401)) (node (lf 11658900736126696767532) (lf 9298167905236374257692) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 942181) (lf 846758098034458644) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 7674512144379207122956) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 7748371182666264117268) (lf 2483134469)) (node (lf 2214830105) (lf 963886881576763476) (lf 1044942872669552708) (lf 2214830105)) (node (lf 7315480645) (lf 927847081589604396) (lf 7315480645) (lf 7315480645)) (node (lf 8389533805) (lf 15570821224) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 3342697) (lf 747687705345048612) (lf 13624500363)) (node (lf 1053937981793255562) (lf 6862891440528599253016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 123157785346106) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028053) (lf 1098989372571549770) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 89620398571544) (lf 909818390368567334) (lf 14161191059)) (node (lf 1107989974220161174) (lf 837755296490520604) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407855819) (lf 1004379691844468744) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 765686709618032648) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 131954482479148) (lf 134153975529546) (lf 6107144219)) (node (lf 1581247) (lf 864786790262095912) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1004400584444756004) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 91268860657676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3293511) (lf 107762072190996) (lf 1105927)) (node (lf 15100813465) (lf 1117015865977405536) (lf 1098989367538319434) (lf 15100813465)) (node (lf 12249052440094292082700) (lf 1080980466318344236) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3506553) (lf 11006607396) (lf 1171471)) (node (lf 25841409253391) (lf 1134990677302902808) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 8265096213702441074752) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 7248535644) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187332) (lf 89620667007004) (lf 11409391658) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 1134992876326191132) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 1004411577682149384) (lf 8389369947) (lf 8389369947)) (node (lf 909407) (lf 1044909887320424456) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 878304194132918326) (lf 882808885621522488) (lf 18143888187405)) (node (lf 565315) (lf 1008908577555300392) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1044940127917113380) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 9395994636) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 7305757411287486660628) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 927820693310341136) (lf 134148204101724) (lf 10773348923200854310916)) (node (lf 8781650092566125297862) (lf 136351119769646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124957392) (lf 1004411581708681284) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187857) (lf 3539327) (lf 7453376408669798318116) (lf 1187857)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 630578720796672008) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 13556596792) (lf 1237015)) (node (lf 7010609527555859234970) (lf 9150449837458353291292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 1004410478438940684) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9002920909869565952008) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638221) (lf 954870335869190202) (lf 111057922768952) (lf 103914654638221)) (node (lf 1630279) (lf 16912449576) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 122606687322150) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 7453367388276404027404) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 8560235083095773691916) (lf 1204363)) (node (lf 1564833) (lf 16107462768) (lf 945859283089244220) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 1135002771930857516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 14966898758) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3473761) (lf 945837291782946836) (lf 2885804043)) (node (lf 31338833158153) (lf 123154966773776) (lf 31338833158153) (lf 31338833158153)) (node (lf 131956429430990) (lf 8265096208204882935862) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007157) (lf 1044943972181205062) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 954870333050617872) (lf 111061815083046) (lf 936836693155233928)) (node (lf 134153036513428) (lf 136349643374616) (lf 134153036513428) (lf 134153036513428)) (node (lf 16711950489) (lf 9298140914424935563348) (lf 16711950489) (lf 16711950489)) (node (lf 16846250171) (lf 7453223270889304653832) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 107214597963820) (lf 13154222148) (lf 10330428900450345598996)) (node (lf 16980091067) (lf 100059182366760) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 9002677717688710758412) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 9002749779680795328532) (lf 4630814725)) (node (lf 2214797329) (lf 1117009268907638868) (lf 9003056050843736145988) (lf 2214797329)) (node (lf 7315480589) (lf 1116998268757737516) (lf 7315480589) (lf 7315480589)) (node (lf 1957999) (lf 884831) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 3457393) (lf 7305676355290286866468) (lf 1946296333)) (node (lf 24741897609229) (lf 8855139800492854706200) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361361107) (lf 9298122885732774887482) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 1044949469739343952) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 837759151089598488) (lf 91266713616422) (lf 14161240211)) (node (lf 35737953558553) (lf 954848888546983964) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 1004392885984198664) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 103363220307976) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361547) (lf 878304193596047406) (lf 13959528528) (lf 10537361547)) (node (lf 1581121) (lf 1135002771930857512) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 882810541331480612) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 115458653700116) (lf 4764852231)) (node (lf 8265006124671490523280) (lf 1135043458626453624) (lf 9002956978249003581520) (lf 8265006124671490523280)) (node (lf 61028331806791) (lf 1117015860944044076) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 122608834625592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 3375485) (lf 846766893926121508) (lf 3154239495)) (node (lf 96218744414351) (lf 10200907800) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 9150666030031676768320) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 134153237332076) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 93465736577066) (lf 10537312403)) (node (lf 94905178124558541550665770) (lf 8855256896282189807644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 74772965220360) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 846751503984590856) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 927848737836482614) (lf 103361341259832) (lf 51131384569869)) (node (lf 1614019) (lf 954868679756480552) (lf 1614019) (lf 1614019)) (node (lf 1099005867796758692) (lf 122606553235492) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490073) (lf 846753699786588172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293829) (lf 3424599) (lf 846758099980615700) (lf 22541129293829)) (node (lf 56628003266567) (lf 1134986279256391696) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 9150539919346505515054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 936856481008582724) (lf 1990771) (lf 1990771))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 936838888621211684) (lf 82209907356971112272592904)) (node (lf 16308920467) (lf 9150404799263056248856) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 123159664394326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 6051198663690790535176) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838675991) (lf 100066497314856) (lf 15570108472) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 119857237147676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 76973062479884) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 945830694713180168) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413228692) (lf 1080966176089964602) (lf 1098992666072973368) (lf 846764701413228692)) (node (lf 12027736546106338197510) (lf 1080980466318344232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 882782500026875916) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 7748542315054057996300) (lf 155659)) (node (lf 270359) (lf 954870336271843392) (lf 134148203970616) (lf 270359)) (node (lf 127008023044231) (lf 1008926169741606952) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040680) (lf 122606955888682) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9740061028098951421956) (lf 3473755) (lf 891794096254402580) (lf 9740061028098951421956)) (node (lf 819750800901554310) (lf 1008885487811002384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192783) (lf 9297996782744185028662) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 1044942872669577284) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724190736521) (lf 878297594512916496) (lf 1098968476817260580) (lf 79724190736521)) (node (lf 12685041813) (lf 8855274908481676066840) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 138553095848026) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 666607515399782408) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 116559171977256) (lf 114361826410556) (lf 12282175639)) (node (lf 33539064438813) (lf 8043735265026314502172) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976450695200) (lf 1004393986301149204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1098953083654471688) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 1044912086612508684) (lf 7158066364012550996100)) (node (lf 1826971) (lf 963883583041880142) (lf 7674755369545411149892) (lf 1826971)) (node (lf 1053962173196812426) (lf 1116992771199516716) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 14966980688) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3195235) (lf 9003056024455457079316) (lf 10403029131)) (node (lf 1400875) (lf 8265096187314162008080) (lf 1400875) (lf 1400875)) (node (lf 131956429430928) (lf 9150666024534118629430) (lf 131956429430928) (lf 131956429430928)) (node (lf 13724936101522781798484) (lf 1004417079669555274) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 134151559610406) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9150593950447406153752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983000) (lf 9298276025712291807322) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727329366077) (lf 747672308692598792) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520954912905) (lf 1597484) (lf 13288439878) (lf 88520954912905)) (node (lf 16980091037) (lf 116553870049320) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 105013293449236) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8560036929110215540756) (lf 10000375941)) (node (lf 6510092321) (lf 1135024766928781398) (lf 936859779342139466) (lf 6510092321)) (node (lf 6241787917) (lf 15033172012) (lf 6241787917) (lf 6241787917)) (node (lf 16175194347) (lf 1004406082942500914) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3277173) (lf 11006312484) (lf 86321394720901)) (node (lf 33538124849165) (lf 837753097467265048) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929188018558074372242) (lf 116561118134336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 1044950569250971730) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074131) (lf 954870333587488792) (lf 103365502009386) (lf 46730922074131)) (node (lf 35737953443865) (lf 1116978477548240924) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 9127583752) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 9127559176) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 134154512400466) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 963870381587218472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 909817291058266148) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 9395699724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 801722103706828820) (lf 11208302727)) (node (lf 1351843) (lf 7084252365015470014480) (lf 9003056057440805912656) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 9150404811357684154414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 127550328922168) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892722831) (lf 3539325) (lf 7453331372673524531236) (lf 13892722831)) (node (lf 1071961176664260750) (lf 6715398552731947221016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916693) (lf 119860592590926) (lf 14295916693) (lf 14295916693)) (node (lf 66528306077753) (lf 6272523563778688778248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 927848736091652124) (lf 107764085456946) (lf 10268876933)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369941) (lf 74774039224328) (lf 8389369941) (lf 8389369941)) (node (lf 2056415) (lf 9002893888271801679880) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 107758314094648) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 13825065000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 76973062160396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 9002920912068589207564) (lf 1204357)) (node (lf 221199) (lf 14228414548) (lf 7453367414664683094076) (lf 221199)) (node (lf 1035945575395639430) (lf 1135039055815114792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 1826872) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 684626317392527492) (lf 3244381) (lf 909808495837659156) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223377) (lf 8855301946572114755638) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 878304191582781456) (lf 93469628776486) (lf 114908697043081)) (node (lf 16443138197) (lf 9150449835259330035736) (lf 16443138197) (lf 16443138197)) (node (lf 14430150809) (lf 136355548954736) (lf 14430150809) (lf 14430150809)) (node (lf 16980599027) (lf 7674512142180183867400) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 123158389325864) (lf 12617351228) (lf 12282159239)) (node (lf 68723839311917) (lf 8265123215508996046876) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101206689) (lf 14966489108) (lf 15101206689) (lf 15101206689)) (node (lf 17249050865) (lf 81373255860236) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 90169885884436) (lf 2483101701)) (node (lf 1564815) (lf 1080977171206242382) (lf 936856481880997956) (lf 1564815)) (node (lf 7315529803) (lf 1116994970222805036) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 1564764) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3178857) (lf 747687701855387684) (lf 13624270987)) (node (lf 102816082649227) (lf 702645107706527768) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 8855301948771138011194) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664576213) (lf 1044946171204460618) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 7748515307749944885286) (lf 10134659219)) (node (lf 135801968320663) (lf 9298275989428408090648) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072629275) (lf 9298276037806919712880) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 747672312182259720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720660063086346376) (lf 117660831105068) (lf 13556744266) (lf 720660063086346376)) (node (lf 516155) (lf 131948911886376) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 1004393987374891044) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 738667311950757900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 765693306687799316) (lf 13221666949)) (node (lf 15100813469) (lf 1135026965952036954) (lf 111057922916426) (lf 15100813469)) (node (lf 7315431437) (lf 1008919572671741996) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 97862910967858) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798154) (lf 3375481) (lf 111061680865316) (lf 85771571798154)) (node (lf 11068532865973856059404) (lf 1008889885857480728) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 131954281152576) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1099000918718709842) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187346) (lf 1116999920173121560) (lf 114360618450986) (lf 10182981046451145187346)) (node (lf 11511056563710617518104) (lf 954848888547016732) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241869909) (lf 882780300131205128) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 801715506637062152) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 15570141288) (lf 1286173)) (node (lf 1153027620231151776) (lf 864793387331960872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 105014367060004) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 111060070252556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 81370034929684) (lf 11208417415)) (node (lf 1351717) (lf 79167790317584) (lf 9003056058540317540434) (lf 1351717)) (node (lf 131405666967751) (lf 116559910174766) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419314385) (lf 122608163848252) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706439) (lf 3441023) (lf 8560172045895129923620) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 9297942723055982067736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416725) (lf 138552290541646) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 7231754255613330292744) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 12616958008) (lf 14295474325)) (node (lf 138001260109995) (lf 7822284264148849655836) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726983196) (lf 9396019212) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023615) (lf 909801897694150664) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186381) (lf 13087752250) (lf 108857825738808) (lf 103914386186381)) (node (lf 125357547602052) (lf 15033172008) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 1004417077253636134) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 7674692288364302270476) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 936825695555420172) (lf 1204359)) (node (lf 1319067) (lf 15033172003) (lf 909830484996472892) (lf 1319067)) (node (lf 7181295691) (lf 11677319212) (lf 7181295691) (lf 7181295691)) (node (lf 136355549880550) (lf 14966882372) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 83572548509828) (lf 3375457) (lf 8560226080294565445652) (lf 83572548509828)) (node (lf 31338833174537) (lf 116557896908816) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 123157516910646) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 11140530214) (lf 7674566190327676371080)) (node (lf 16443023509) (lf 119856968712216) (lf 16443023509) (lf 16443023509)) (node (lf 16711950549) (lf 8855392031758801862734) (lf 16711950549) (lf 16711950549)) (node (lf 16846315739) (lf 6272631650169745866760) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 138551552344104) (lf 115461874925636) (lf 13745439023113)) (node (lf 12953559227) (lf 9150666010240467468316) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 666609716838957068) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 738671708923527188) (lf 4630618117)) (node (lf 2214830097) (lf 981901280086278228) (lf 107759388033092) (lf 2214830097)) (node (lf 5033730061) (lf 954868679756480556) (lf 5033730061) (lf 5033730061)) (node (lf 68727060930605) (lf 15570108511) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3285391) (lf 9002758795676143108132) (lf 1155085)) (node (lf 1053944578863022218) (lf 7084252369413516525592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 131953878499386) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582645) (lf 1099000918181838922) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 107212584615960) (lf 936839988132839462) (lf 12013723795)) (node (lf 1107989974220062870) (lf 864776894657396764) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410684874907) (lf 666607515869544456) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 765686710691774472) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644171) (lf 136350381572140) (lf 115462680232016) (lf 3959644171)) (node (lf 1564859) (lf 11677319208) (lf 1564859) (lf 1564859)) (node (lf 1597603) (lf 105014366765092) (lf 1597603) (lf 1597603)) (node (lf 3383707) (lf 747674510131773452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 108861583835156) (lf 2617319431)) (node (lf 12953329809) (lf 1135030262339436640) (lf 945870277131780176) (lf 12953329809)) (node (lf 12249124497688330010636) (lf 1117009263874179116) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16040714415) (lf 107758515421240) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3539321) (lf 127554355527716) (lf 1140973579)) (node (lf 11142328850567594852390) (lf 819738698689380376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 9150539929242110165056) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 14966161500) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 107212853051420) (lf 134151828045866) (lf 86321931657363)) (node (lf 67624059232299) (lf 9297942725255005323292) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241869853) (lf 909832137216704520) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 74774038904840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 878307492667850806) (lf 909830483788398648) (lf 33537050976269)) (node (lf 581699) (lf 1080966172666970152) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1044925280483532836) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3342675) (lf 7453331363877431509012) (lf 1122313)) (node (lf 125355399856260) (lf 954842291477217296) (lf 1099005860212736104) (lf 125355399856260)) (node (lf 8191291231262545068174) (lf 7822347324439237607470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541456) (lf 909834883244310596) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 44531361898509) (lf 1597475) (lf 891802893421166628) (lf 44531361898509)) (node (lf 16308953267) (lf 7822239225953552613400) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 131955623329876) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130793) (lf 8559919828922833928200) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910035) (lf 10939105320) (lf 13959299128) (lf 1677910035)) (node (lf 9224227824150620029098) (lf 9298023790048298139676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004411577950584844) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 936823495458422792) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 945870276460675128) (lf 103914386137229)) (node (lf 56630687883271) (lf 954876376337989672) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 1044926379995160614) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7674728317161321299980) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3326259) (lf 945832894810177548) (lf 1335435)) (node (lf 1826977) (lf 16107724912) (lf 103361341521980) (lf 1826977)) (node (lf 129207314800843) (lf 864791188308672556) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 13557555274) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3490145) (lf 8560235087493820203028) (lf 2885902347)) (node (lf 57728185999397) (lf 131951059927056) (lf 57728185999397) (lf 57728185999397)) (node (lf 123159329751184) (lf 9150539923744552026166) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528306159701) (lf 108858899685446) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936836693155217544) (lf 963877532305375248) (lf 114360350015526) (lf 936836693155217544)) (node (lf 134152365310100) (lf 138548666662936) (lf 134152365310100) (lf 134152365310100)) (node (lf 136354475983060) (lf 8855446078252865290324) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846119099) (lf 738665111853760520) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 102265520603180) (lf 134153572876356) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 102258474057768) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 936830092729516052) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 6125057699778824273932) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 91269397528596) (lf 9463472261)) (node (lf 4362346521) (lf 1135023667417153620) (lf 909835982554611782) (lf 4362346521)) (node (lf 6241787973) (lf 1135012667535654956) (lf 6241787973) (lf 6241787973)) (node (lf 7584211023) (lf 1826924) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020038157) (lf 3482023) (lf 7674611236765148987428) (lf 3020038157)) (node (lf 59926403964965) (lf 9150287705672744402968) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 9150593969139103825978) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549861) (lf 114356457824336) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 878304192119652376) (lf 1044926380263669798) (lf 14161436819)) (node (lf 66524816023607) (lf 963856087935942684) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 747672311309844488) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975676) (lf 107761266884616) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550643867) (lf 11678277678) (lf 134154378182736) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 837769590141796392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 882795693293994020) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 6567806579146423091212) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 9932865556) (lf 4765048839)) (node (lf 303139) (lf 5756068777307456864272) (lf 1044949469739319376) (lf 303139)) (node (lf 61028197556295) (lf 1135030259721961516) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 114355585286200) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 3391869) (lf 882795691481956388) (lf 5301985295)) (node (lf 131403384971431) (lf 1008889885857513496) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 9298239982621621616704) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 134155384815724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 837759151358033948) (lf 891806191956049962) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 9150404801462079504412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 105012488011784) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 7453367386077380771848) (lf 2105567) (lf 2105567))) (node (node (lf 85835946946058649289785356) (lf 954870335600754742) (lf 1098981670956531768) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1008911876090232872) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1098983323445657636) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 882782497342423052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 846758101054357524) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 864770297587662864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 9298113871936450363438) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389073414974177288) (lf 89619861667856) (lf 936838889694953508) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 9297978751853001097240) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134471) (lf 131955757547606) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 6124985639985762959368) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659591) (lf 102265520603176) (lf 884792) (lf 5838659591)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 122604942622732) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 945830695786921992) (lf 8658067521) (lf 8658067521))) (node (node (lf 846764701413228684) (lf 1080971125435793466) (lf 115455969345592) (lf 846764701413228684)) (node (lf 12027736550504384708614) (lf 1117009263874179112) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642343) (lf 12819185706) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 891789698207891468) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p34909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44e63ad87630e752bf61ea803b02a24da41f344c78d36131a569cafd15a54126824913909ae44ca6d6cdad1d9e135c74853aba33e419426b91c6898f04fc26353a9963a01fc55053a78ae21e2c2c3931b078932461f0862b0b712f8e2d4801b05190de61db8378961f085c11081ae95fb2bf41a3833d17952bf65f183411921087e10f822d035d2b4e57e8ad306762c3a9d2d395049208840fe53a3826a13229d0c013003602329cfd39727354e762be85790a454e6e033828ca73315ec2be84c2a72f17dc2f9877485df09941775395849206ba166c2cd1f414e4e1f18135098d4e4638a8378a61f1e3c987538f87c6131a9c6caf506762c229c5c5e100b2182404188b391661f0644a87c0a71301040d58092a70f0cdc0c3818f01254e161ef85ed0819213e13485ef05110f361da825307460f32406c84f10194e0e06c82da86f70edc1bd53818c5602d415b42e987760ba29bfc3b5049a0f229becfbd1f920b0c7ec537b8b8218229bcc2e526ef195432885b8a6e7098c04c82ac87a31e7c1e85371a6e24dcc7fc843520454dce9b8937308663ff29bac5c107cd4dce21c9371a01a40242258ff4a6df098c05182ac90972254425536d825200e426c92d925a205423eac8950fa94dae1a686a4a6d321343ebc8350fad4d9e02880d29f03112c2268ef89efb3df426f84d31f013df67be84d91f0d4d962d285a70e414d8e2ce859f0e411ede2fc87b6a6c31e7c12d83cea6bf19041d980d905b14d76072811aa6b70e949acc793079d4d5e32086370ccd4d563bf83c2a6a715c43c384930b114d4612b83cea5ff171401792fe8557172430f826301324bac15588050fe94d3e40c87cea69b4cbc3c687749033236440c411f8c7218d462f4119823e086c08c534ba6960a7414b90b0a69744a414990dea69304fc265432787620c9a9a3c7bd108d4d162ea80d2a62f0eb498b53438baa4d0602480d2a67f02ac211533d838206f4211533b8afa063401381bb04614c861d6878726324c8441b933991d6203299bd02f052640fa99ac5710b120784999c899266323843f0532f8e221c3c2dc524984ae039408e4277a1a2447c1498f4281a7099c13b40cf819e0034069428b84d20a2a917c0ab08491ede13487b6a44f46f421a91aaa02f0ed43cc83d0a00b40149178ff7244d40168028437086a405a802d249089e4012996c627084a108400f87170b714cae1da83d0a653083c08053278e261d02992c1b50a653fde21e84351fed4c8e3208668a643190413d82da88f315fc07884789ef302ac21344bd8e2e12f42a04f619ec23de42278ef2a63f4c7c917844d202d4c7e22584511fed48b68099261089e48b298ec571048e4c5c2c4931b907e227e450889ea6330ec419d9317848e0f1a98ac3b104f6190416d8211065104be023812f004d4c4e38681b906bd4c461db871d261f191c3ba530d8af60edc38f877487df013c1f7420381ca095c08a42018402085c101530b89c2049c0a953098b8609ca983c5e700be0ffa982c08111b71fdc3dec8db0f794c0e0878090a603193433b52ff84be0b2413a52fd84be1fd413952fb8e2a1dd297cc78f0e754bde389873aa5eb21e447587d8a5e70a8413852f18f4a2112977c5a10b361032976c72509be1a9a975c25f006a0b2c13a52e9819207ac0f88230a5cf0da411852e583ea043406452e38e4e1a9a970c6dd03260cd296fc021001a0fba96ec015001a0294087808f034e068411852db89b204a40a952d98b9a09d296bc23b042a161c3f488eb112d4b561ed867f025212da969c15325a31fe43e9c8b70fa51bce37986f90ee94b3e0be86c9033e1bbc966c7dd11422352965c64b0ced4b2632682e8a58f1c4c2a040978152032204ac09700160252834c6f70dfe1dd233dc3e120d119d633a875d0cf541a631580b5084904c6834831320e504be098812f04614b1640c88d911894aee30487ffa5761ffa23cc65708f14b0e1dd82e6a18315fc32b847c8e8b0b0c86047438e861d643a252c1830e06ba400c57f08f11ece3d9880090ab225442a52bfa572464a427c8eb11711e963d2884ea57b213c95dc8d9115d217e45f885e89e30f74278480591b2201242cc85110b14ae621c919890e7062411847ad8f5a21ca458c5e107f91ea63d488b090371eb440d48518f52214295bc3dd09da0fb2278c5d709e14ad61ee85d307dd13c627883f085c70eec17152b38f021baa958c4ed255f0f741f852a9a5523e8c2e98faca55b23643ff52ab87ba0fba954c5d50bb63fea953c105254b22743e4c8bf0f9106360c68191004d4a8e0c7818b004d4a860c28183004d0f3e1da83cea53f1c4c0e08540a53b036408147b780e60a321e2c3ad07891ed6320848d0f0e15cc06c82450b12225c44e87b70f6a220c3e488bd0a66040421e8666a53702ec07d52999f7a0b2c8aa52979f42436416290b885bb09a416e82b0a52b086411081fea52706f40e08426a5231d7c3ae83df07c211f28f0d29123ea113c8f05291887a10dc8f5528f889e483a946c21b044607fa138c25f04e14a2e3b08759037e0de2944d285250f34242478a9ea50b12342418ce8a5071d843af928180d601bc11843f380960fca93fd27f250200ac0178f8ca50349fc77e80351dc149fe016803300723b8a93ec2cd05863ef293dc2c3059242e293cc2470785) (ReplayFast.packedGroup 6 0x171439947e184761f8297ec5cb25f94ba602392e8a5af15c496b47b58a921ed2173c26905cd4c9636493bea63f0ee49c3531d87764de298cc269273d4c3e11d9334a5bb029c96e530b84d24f8a2c3c7830b0d4c263bd9356a5db171497652e58b9a4b8a96cc3ad263948b698f922ca53708dc94d52798af64f027fbc57327792b4e01893748e231c4498742cd85920b3247ac3b3270523ce5798ad291e30eb49aa48ef84be4db2155c2cb055523b63ce867691d715cc99248b187ae22c2470c03925b1237e12f930891b31e2c98c48d3885e3fda466c03f25c922fe1f0932c914300ec9854895807e4c0a1e3c3ad078d0b661d982d8855b098c156441d87b21072444c243253916262b8858887f30f5c1fc43ff87ae0ffa194c3b106510a06130828084ff098413f42db87660b6a1aec3af06b90b5e1d982d684e7097c139427584be09d2178c26505e1210e1d6927887870eb41e143c1875a0f021dfc3ad077d12d61ed84b487f70f5c1fd43fd87ae0ff2200c3d7080112c61ed84b089730f6c25c44b387b612ca299c5730a6511962bb84648fd3210c3f4484190862102418c843106120964218824902f210c40b47cd90861f3210ac8a104291f9645087e490c32284430486b914221aa41ac8a111111f2e45087ca8fbb22843ee4009906a0022419c83510651ff641a87fc8f8720d43e1481f906a207a3d7c8950f5d224644a889090eb225443a4061917e018245ec8bf117921a645f8868902722fc409480b917e202a43ec8d310f9231e47088de910b2384442485d91c22172415c8e1105520264708808914f23ac45347b191d61ec2441c8eb110521e6475887890cb23ac432482991d620a2410c8eb104122de45b88c6904f22dc413488f919a223a3f9c8d90fe51e8e46c87a290db2364436475791e21d5a474c8f50ead22b64768756915723cc3ab48a991de1d5a453c8e90ead16664548598914b229c2cc47f3914a16623f8c8ad0b311fbe4558598842b1fc410a47ed8fde08523f4c7f304291ee63f682148f631fa410a40618f720182004c7b100111ebe3d780088f571eac00447a78f4e00223d1c7a300110d6e1d7835a86bf0ebc1af4361875e0d82298c5730a6113ee2ba84fa89fb15d427e44678aee119a25bc3db096d50262b885868b0715c42c145858ae216129eac24727a94ee61db93b887e30f741f852c78af64b1a1e8c25b07a14e6e134939a87e70f741f94c9184d632429c8c3b727214e8e1f193a2a6a709149a953178f164c5a9b7c62126dd501e12b935ca67b0f8499e533f87c24cfa9a4c69b26913de61f08f78a5d717249755313875e4c4a917c3e1245d4c1e1eb930687df0f741f744bd8af612f2964c3bb25914e6602592aaa563174c95852b7809e4ada172c3bb05c90bae1dd82ea88fb15fc23e42b184d60ac215ac26b05690ace13582b28a7b15ec29e43ed87ba0fb21f5c3dd07d510a61f0842888470f84211442187c2108223bc57f08ed11d62bf847488f715fc23d433387720cca19bc3b9066d0ce61dc833889870f8c261437d876e0df21bbc3b706ed0dd61db8374851b09a4146428984d20a22147c269051d0ade13582b685bb02b416e44cb87c6132a262c3e309890a1e1348286881f0f7c20745098afa1422198c3b906610cd61dc8334860709b418142b984d60ae2206c3df081910261ef840888170f7c205442587c21092213c3e1084d13261f184c887970ed41e543c9876a0f222a2c57b0a8915062bd85408a7f15ec29f45438af6150a949c3e1252516462bc859088230f7c208538187c64e625f1c26b270116de2db8be2a6b709349ad52e187724b82a02c04b256913c602784f0a807193433c5401824e0bbc9a78152a7ff0474035828a8fc315c42c3889911c21f841d781b325ae079406a80b702294ff60ce93fb91361f6e46987daa7f30aa485c42e7850e0a342f982e6a7ef0b8c07680e501191fae3f58214a7eb00ec1f353f382a64fc69b483e69007234c401488191422202411c8d310454fbe3268672a7db01fc79d53eb84a204729f4c6a507ce212c4645049824e2bf2820d04120914f9e12683cea7cb1f5446453e380d64f7414553e18bee17bc380441180e617e420853df84da1c543878302a7bb03b407480269eb7157c11d8777250606c40f093331eb50f9e1ea83e6a7b7004c2d080d2a7b316a400d828aa7af0ee436b818706694f562b8878b0b0d4f4682f918b03ae3f529c6c38327a1410e821938d15960cf45e1538d868e4e32897c7130e7d410e5848c8906822f6a263c3e3098d4106820904309c244ba820c4d909aa41029e9c38d27a3157c9d353cf8776039496453cd84ce010c9cd93cb8b36034a9e4c2670bde4d14005828ca78f08e41c193c58366078a9e1c4e109b248ca9e0c1c901c208c29dfc7830aea4ef42558883110a23ac470889710f6161c10384fa8fcf210c3f353a7848e4e9a9dec1b90e1a12ac29853bb84a206ba9dcc71506ed162e2b8858a87e301141f853b78afa15e428f53b58bde18529d9c6490c8e16e29d8c3b9030e0cc29d7c5710f06161c37493ad9136234646988d09eb715c411d855f0b0d2bce5798f5b15920cfc5624f5b86960d145e04af3869a0d0c1a48af29ddb3bb47ad81db03ba3b827adcf1103ae3bd2784c5ef0c213bb67848eed03b23d6a9b3c5db26cd)) (q (ReplayFast.packedGroup 6 0x55de41494b6aaeb0d140bd86cb065155ce7eb82cb21ad55c67e382cb218d55be08f863b1a554ebe35093aeaadb064c284556b8482067aaafc6c90dd5501e0bd8b92827304f409c82308f3f080c07294c30eba0ba4033879f0f3a095caae94072abe558c1cb8be32ad6127423e85f90a1e103aab5cbe301ca0ba4033956526e12f5e5eb8c0f296e2d12ab4c4bb0a4d559e2b085630a922e42ab2c0450125558e12b83c8aac311f424e555f84ae0394aae955f17c60e5c1e4555fa80e080c07294c30eba0ba4033879f0f3a1e643af82572aba09ac1da851f093a14a40c4847d2522022c11887b725c202c417a8026aaaf15842b1855b1715530e12b932aa6e3530c9b853fb801a00540494b938f0609049fd4aab95564d646968397197e1c241d08b93036631741bf82a701520d84aaa88291a52237431b877b2a521ccaaaac79d26760e5c15b85a50b3a55529acc3a326b12aaeaab8aab04ae0394aaed2c30eba4caaaadc00b002a0342aabd5572ab30e849bf555781ea033aaaac61527dd554e0df839b03f155461db81bf0461553e0df837aaa9b1e1c31b87070a961ccaaa5c65701e211eaaa4d0c91f920af48a3554787020aa4a3c554586c255141e2544f85520e0438681b9289e0d84aa2c82b1071550e123944eaa8320a41b0553f8902123c54a54cd81763e829abc56d0c6a1dec11d848d29724d5ca354619914e533230bc6170b361862994c2370f961f94994553d81b608dc244953ba97254e69528100a9d31e1c12294e882d303b414182e882b7056c0b480268fdb1fb4080549b848a526c0815537807e0322a9ac057050154ce3b28540aa2b195ca8a55318c520adaa97c4a10b2154b611d848d297154ae383873291cf239c0f455298ac215b45c955278082023aa92c18b0661548e2328869113954860be8214aa3f1574120951da8125064398551b899613caa35c77d28d554669ee82e8aa2f0f8c1f0853eaa2b03c41745513837e07f2a88c2110205543e23c8be3284954360e28230aa171e7c2c847e783661c243f381e4a6af22743a89356aa13088c2a1542581e25092a83c24f29655416a4783c6aa070104a068026aa03503404654ffa8325022a7ec223023953ee02283eca9f30e34a7754f78fb620ec1e354f5a6620792a24c2472891489e9139194a85350a423254f382960782a78c885113153be1e294ed83ca1f9441f54eb81b60402a4ed49d07cd53a631f80db27c5539e3c89464a95f192ca5742ff85060bfc013533b8f3a4d420bcc0c7267505de0bc817705de206c3d554b5836652d2a72c1bb037a009aa5ac38b29694d6612b9358a9c707040ff54e18d1e4e4a3f6c7c90fd9219e4428866a99b22e4333535f8c82036444b889d26721f2445e935f299a0402a6fc75b0ec61d02a6ec77f071e52a2a6dc5190129536621b919ca9af1054a6ac64508c91a5634a8774a9a70934a68c79d079d533e32282d8a99b0b1433354cb8c1253263d487f6a98f4a4c23e54c580d2023aa61d4c3089a10ec8c954c3a33210dc8d754c183660e0c0f254bf87221dfc1e25429a8520402a5ec237297252261c59488a977036408054b98aca1df42c454b7836652d63848360a9671e6c2c854b1848e1e2c2c548738afa21caa56c77f295952be3ce8678a95b0f1439994ab918e20e2a54c243017e51faa53c16102ae009aa52c2a906c14fee2c593fb033d526605d9498a947012c1f6547b8f1251eaa50c2e305d2194415b549f841e51faa4ec7fd1099526e952858aa9330364154810126be525e99c87c4a92b08a40d754938e1a105429954918786523e3ee819ea91b4a8c19b446781be119aa45c71f0a8952260d985650476226499880bd03c9521e1288114a90b061c19a548381b251faa40c047019551fe1e2945302010c0638c8300a8fb038c08e430183860c041be547ba8b6230c33348e78fc61f6c0ce47eba6621faa3f3c7330fce239aa3cc1b90e1a0d82a3bc29301f551d60dc8532a8e7061c19b547180ce0a2aa37c2bf221d51b63be85610c7651aea0d8588a6534ca40f254698bde0a2aa33d453078951961278590a8c707042a154618bf2103aa2fc223022d517641a88e4a86709240b281faa86350cc33353098e124c2432082a90cd722e499c882928620b62332c66b0e961992a2dc23928a95166a279457907e227c2c554558f120f12a29c7cb107d514607292c285a30f14168880b1079513e3c583c4a89b4ccc0f2544b81ca509aa24c78b078a511e98d8588a88b174430a5443917a19a2a20c1b303c950fe01f943d81560342a1dc4411f9550e60f293330b1150de3a383c4918721044615435868e0efaa19d42b0b151f763ee883ea863083c1b0542fa81a0242a16c0d5020550ae44f88c0a85321943e254278c9a4b0aa12c6572585508e32282daa84317b430a541f8ba60faa9e0c103278219a2a0ec7ad1091506e3999419918e2262a0bc29b21ad50561da83d0a82720fc44f93d4a823212c3f7540f849a4caa953c245091e02fc9538588a81b018c0328230a817094c99553e9842a22aa9f1c1010cce4f063e688c2a77f192c23d53bd802a02329cfc5cb27d142be13d90aea70f192c33853838efa1594a04537989aa41529bacee91e960b14799536d9fae473c1629152a6af22f433353558c9a0b9299ac361106320c4451532d8e62) (q (ReplayFast.packedGroup 6 0x4ac2474ccdd068a323a40bc81711d1567e24c811cab3b0edc1dd9590ab3701442ed92aeab3330f419e8c26ab2f1a04093959705de207440c87d5118a05441a586a4ab2f0cfc19e9594a6d71a04093959705de207440c87d5118a4dac0a8559786820d0cacac15127ca1a92ac9c62b0571564605482b0ab1f054496888deab1b1784ac5c05907fd0fc62eb83f0ab1300e40a892d104e5561e2f0937aa72713fc9c9558589fe560e2f6840eab031a2409684b4aafb175c27583f0aaf709d43529577916e1fe2ab7c0452555557634086a4aaab174c1f855238d1e4e8aa8ec3b90776542e0338286a9ab190433353bf89324efaa3fc3af0e12229aa29c821106d4926121947ea48f09ac13482e48d2b1a6434a4f5b8e121cca17ec2fd02821a3c18f4c618bae4e625ebc79b04b2126c2c84b9781be53525c6c75b0ed619ca5b0c6c902fa13f25aec24501b6548c2c54b5384a60f225a5c02f053a173459dc08311b609ca597c1cb0e3e1502594c77d2a392c1e07080e3004d2b660de81bb15a3022c0448026957b514c1e34aab8366201e384835e84b7096ca85479f8a92105424092468e0b091424494ea86531b3c0c0832882d3095c07281692ab90f462b281e486b705f436484fa82d305a41ad8257202e2e349ac9415023d05a61ad8257202e2e34072879f015255bc13583b502d24cac1e883c90eb6302c5298397056e16942ce955526823c24563416986b6095c80b8b8d01ca1e7c054956f05be0a9c1359359076a1c1499583d107921d6c3af837f07420e5c55582b70b4a16742d7955526823c245eb8b3b02d22b1c5ea8abd18191c164038ad10ef61c1255ec709075e1dec5a18bc917f252dc3658abc8e0b0d6c12b9017171a03943cf80a92ade09ac05b83b526560f441e4875b07420e5c55582b70b4a16742d7955526823c2456c8b4317aa08d42b6870495b30d3465e4ad1900e0d6c12b901726b20ed41e88d2d181a0d348bf480786b64d641da880707a22ca2403c35b054e1e7c05b8257076a0f441e48adf06fe0e841cb82cf15762c14abb8806957b20ac2bb957c8fcf15248e5435b84ae405c1ad8b8d01ca1e7c054956f054e09ac05b935926560f243ad875f06fe0e841cb82b70b4a16bcaaa924908fe1f9c55e8ad116762c1c5a48b310c6e2d12568cad915aa18dc5684b07a50606c400587772af2050c0b58f5b261e15946004abd8fce1e7c13580a904ae0394ab7932b0eb60f241cb82b70b4a16bcaaa924908fe405c5c6859d1e124d041d0837f0ebe1ddc1ad82df054e02dc9ac8cbd157a2cec0058169250655e40d88143160e08ec0ef93330b152c1e5838b2f0c6e2e6c1a18b60965f2d4c1a18b4a960f2e5c1a18b5c957b2b645978637160e2af2597cb2f165a18147a48b6b853a435a583c23b297218dc44b9577160d1f9e3cf826b0152095c072956f26561d6c1e48397056e16942d79555202e2e342ce8f0926821f9c563cb6b19791f9e3f3823b04ae0f241cb932b0eee405c1ad879f016e4d646308ad5158e15943824c618f3e09ac054825701ca55bc995875b07920e5c15b85a50b5e55541d0875f2af62cea5a3c5cf07cd2cee1da812f25820a3245dd4190e691f9e3cf826b0152095c072956f26561d6c1e48397056e16942d79555202e2e342ce8f0926822f8c1d0837f0eb21ddc1ad8571054e4d643f3917f16d62d2459a8b31168a2ab41d78709168e22ec5eb8c6116761b8cabec63f1159555601f80672afe4e6a630c25707920e8480b8b8d168a4cac3bb924908fe2f5c330863f16752f5e1cb8be30742095c072879f015255bc16f847d01a21edc02392c0968f1c2441588c706c255340d8854316811f9e5a38b6b22fd1c161c587e686b71c141ad856123951c165c6870506b618d431d8c6096d7436414f91ce8e0b0d6c3be824104ae03943cf80a92ade0b7c153826b26b21b84aac8b8d26560f243ad837f072e2f8c15b861b0b4a16742d793411e1255f40b4957f005200fc025924908fe162c44b8899113a20a446388bd0e0a0d345eb85610c6a51ac39a87510dce1982382c77d0b1622644638897105232f45eb85610c6a2dac8fa91eb21c651ac39a86030bfe0f6497e825f0e0a1fca65ecf3b22fa0a848634b8d8f3e02a4aaa4b6b8efa15842468635281216de44d889d11a222f42db86ee904b1d4c33445b78ea619821adc5b72ab20d6a3f0c58b2aea209445145b784ae1ddc995435b8482095c072879f015255bc16f8279054e09ac05b9359076a16dc80b816926560f243ad87590ebe0dfc1cb8be3056e16742d79341025e55fc01f924908fe0d6c19a92e1063e05d4110869d0b16226c4688b6b197a2e343f085432acd2e365a49581171932f65ec8cbd2b030d34aaf4b6b9736330c2b187e086b70dfc12082ed065608c40d8858b112e2264414933106b62dac2b181e4aaff4a8c01382f5066955be174875d079e0e5ca5045b78f3e02a413580e504ae55fc1e787590eba0ba42db956f249200fc033939b004e169415b81c305f20de2ab7c2572afe0f3c3cc935908fe55baabfc79f015203941cb94a1056e1694abec28d2af7002c068556f9a2609042c5889b104655d464d412f815209ac097411faade047c62d5579a54206baa26c5590aa6348aa03d44d28114cd61a2940695b32b645578ae5036608eca5c87092669) (ReplayFast.packedGroup 6 0x1fec3fc886d0faa22dcaff52a98bc654d2883cbe905423e827d8d1071f623bea7f4c5e10c113ec60948fb10542563c7f451078b76441c8868f8b054204a401482730ff61f540a981d924e93dd621e8f74a20f4aa42289106a5530b2c621407b8c6a33da004c5bb2bfa002493b910b205204a401492eb0ff61f540a981d924e500262ce85bb0b3600a4006800b00f644247c4902704be0024805c8770fae1ff496d80c311c1002633f81290052003400584b5096e13d4295840f084e491492980590136002203dc67f025216742dd859b2c0a4aa477b807b0012581c25b852b084e106c805560784be21dc43687fd118a238431d86a680f704a402c9001081e13d425a88770fae1ff40a8807b04e5002612f867f02520f6c3d180090f9e231443b95ff82a21a9425a81952bfd5816b0084512205580e43b87d702a1580633f812904be0b2c47788e1032a1fd43fc886d116e12d435295ff89ea1b8429255fda14a429c81c8f990cfe4bac3fc88b70d4e1c9485055fb8d7e1cf2afcc6dd2ad957de2ce859b08d21034afac015084957cead686eaabdb57b470955f1847253baaf6d5ed1c7557ae09695eaabdf173c01e8274abdb112c71755eb8d1212daaf4d5c31155001e00382f0abcf1da43b08740abcb1e1437583c72b5b210446b4c318f0a0f1a04ec3911861016e130809d00b600229a7c59d0b5a1b0a971c52d096d3a8e093803b02a24d3c17747b38f662132744c5ed2b592b160cd8ac49b7b3a246de8db09d1f1e8c3e74dbd9d1e0c1471d830b1b7a56947098d8b1c52384401d92e311921f5496d81db1c5d3a3e1868e409bb3066c57e4dbd9b7a172c7094dbd9d1236f472085c7061a37626decdbd061a3a3a744cea30b9e172474455e3803a003c06655e1802a0332adac03f2b69577e007801d019557760e780ce9677015c1498b3a9d473a8c6c58e0d1c265694aee84d71c5157761d5803d0522357aaedc01d01a14b8e26c867f25c53a8e70983ab007a3a8c46587fd04e60a447064ea3860e3a8c18795a52bb63904aee8e1095cf0cfc1a58ae6abbb19f435387291c5d576e72084d51c51576637386a4abaf0b2c13855b980b256e2aeac5e12ba7197c30355c1810222cc30355b988b60ff2adbc5e10c0d564e0338e08ab0f1a3c9c754e18ba213ac9574de182524b6c3538559096d0eae6f083b90776213c1d554d58b5a0ae2a14c6fd0c1d4d1e9a383e69da700f46af43ab9bc23b4c1d553cb89ca4e3a97ec0b90f453b761a2834b183d3b4e1dc83bb050e002c1dc83bb27960a22764c00b01a53ad61db83b907760accadb82b09d0b1f0434143abab820eac74285c30b8236f2742ce850b9e37521d5cde12b820eaa43fc86910fd3a8e1db83b91cf704cc1814e19821e382602081ab011d38060be955f1bbf4b340ce4dcfa9aa203447a4da78cb6181a64fc33b193d359634088b70d49350e27090489a6700f46a182728d070164041462f8072066c14e8b3a87ff1a3c09a84e9271d0eae70983ab1a661a0c71a83ff1bb218bca8e8d649a871fdc3d495868c5f00f41508da707ce136c76943ff9c6a36c434083b707720eec31782a1050e0a24a8e83ff002a169430f82b91a8534ce6998e0a9abf52741394d33876e0ee41dd8d5f050d18be01e825f0bc20f5413992fd0ff61fdc42587a907ce561c303869f0c5e1fca1d5c3b707720eec1d58e0b1a66357e00b83030b4e0a226abc0310cb9354e02c819b010534ce1dc83bb050d0eae1d58e349a63002c06643ab8756384c71d951d0896357a1ffc43507aa0ffc13288a510a256e41dc83bb050e0a24a8e8055002a16946a98d57084a116445843ffab720ee41dd85df0bc20a3c0338d5287570eac15083fe875756e469983ab0d0756e470c43ab87560ffe6de8dd90896373a1d5c5e100b20f5cadc8773045e0eac01783ff1a623a2446f86830fea1fec3fb8e010f4a1f043d48ddf11620204303847d01ea196c24584a11cf5369e01795d287ff00bc2f0805907ae0ffc5698845109a211c3d287c30ffa1ea44588083010209c43038609047a121406d80bf0f0218e431f93e287ff00bc1ff865d8882113c21a88df0bc201643fa87fb0fee1e943e087a91162020c0408607047a036c32e942887ff13342f080591c121e941ff84f51da613742678da729c23b22704c02f0fea237a6efc3b70776360631580b5057134ce1db83ab07763a3c7518d331bbe3b741ea803d0d06382422784351b023ad40559592aba721343fe88de8d07178402c82650c3e0afc13887f50ff61fdc3d287f30f821ea445883ff0d121a1c34180830c0e182431f835b0f02220445555d1805e237aae0cde12b820eec1dc859b0511573e00792aeab9b169421255c19bc2570495555cb825219fc25a55c98f5a214aa65c5c32996237a3dac1b90e1a1ed2ae3c5cd04e557163c5854925b14dbe1af936eab8715dc06f82148f4f21443d355c187720eec0058286ab7f21d43fd55bd8f5e1feaa9fd53f19d2121454e55bb8ed208942718540ab730ee41dd85f900e60a3aac7c0390336563aadbc5a5002a0a3aadac08f2b67005406555b189fe103aad7c4690cf50fe62f083f8ab5b13fcad5c069081d56a62eb83ea98cb0e2c6144ae998ca0d1457455a78d1e1b0aad2c3b70772568e09f869b060556862e9956ea563174c1f94cdd809e)))) (q (q (ReplayFast.packedGroup 6 0x4d426246c787c64d22343cd77082235aa321c069081517963be873487ef15b424880bd046e1dec1c8949f29dd0b565c5854b170d09c638f81cb06f50856343870905e107562b086eb275a50220e8c07328c105fe2b8855d0d42161c9d686ea82570e749c840b98f1e4bea030c1392795017610b945e8053002478a806100ba0144022804f1dfa04a433f84cd005200340958f1d084e14ac25b88770fae02e2095c051008a04aa05cd2db03b23c7a02ec0611e2a19fc00484cd0052097c2e680b902fe3df416a82ed03aa017415e88e10fea1fec3fc880510da1f5445b84b725b61a9c35281d103b21de4383873311ca237441a882926de14ca0eac67f099a0114014800d25d6402c3fa81d910da12dc2958427087a3dba02ec02901723c542e68009099a05fc7be825f0cfe01141ed827111c223bc3fa87fb0ff221b43ea88b7096e12d496d86a70d4a15cc0be81d503a207643bc87070d921ccc47188e510fa20d427e853301361ebc02e8d5d042909c616a802901723c542e68009099a05fc7be806100960114027800d04e20fdc3ea92db1e6a0adc1b18eec87ef17343fd90871f223d7216ac02901723c54004817f008a003416a82cb1f0a09c6165827085ab00a42e684cd1efa097c33f804511c223bc3fa87fb0ff24ab440c886d0faa22dc25b84b525b61a9c352857302fa07540e881d90e0e1de43648f4f05e20bbc1d78345259e067c3ec8821105221e43d888a7065252dc27e82d50bca0a5413ec05f04fd05fe022804f1e0502e6027804502523c0a030cf15001201140278061017204a4786843b1e2102e60048f1500c219fc266804500a2013c014800b01723bf4786825f0b9a026c13e87f502fd09f62d2861b07b621b43f987a3096a13d41fb8f0a82ff4bac78940b99e2a002405c80451e9502e6030804500a202e412f817e8173171430d867f07b609f405c87f284fb018402280510fea03740bfcf1d025710ec78f40dd8596238205cc02900c2169433f84cd008a014400583db10da12d427a840f01721e8c1fb8f691f623daa05cc09b1e3a02e48054061808a01440308f2100a201147c3406181ba0bb4014804f008a1334315861b0cfe0f6c12f85cd00c2421c094812b0fea1fe469c8d371e263c0440287f3116e0b2c97282ab26e61a9c35286430e121de436388ad10560d7a06ec045009e40dc030812d02523c12030c4cd0b9a002c01480450cfe18ac84387f9116e1a94353877904be186c1ed87f50fe621b42d284b7096a15cc27a8707081e3cdc2288f350d9a097c04c82ab0f460ecc321817f01ba09f41fb80610ead3cde79b8f6d01320fdc3d15087a5d609d482bc2bd1e6d40de02880451e423e1e2288f1e9e2b0114014804f1e2a04a40288f23001213347c58f8720151a16342868906bd3e1e0ec8f869efb0b1c7be500ba5a64baa7d8c4d90cfe04a40ec852d25b612dc3e7c86d0f9d3c2e2078f0a90eb57ac40ec87510393e76ae484b09f230d8c15b400980120faa7c6c7130a793df60eb92d304e93b8615a83e98b4a0a2a138c25f09b219fc09481d925b61f3c3e9886d0ff212dc470852b0a5a0af47b98f3701f318ac213400980960114028804f0052003400583e50952175c1f485d3001203e47be800b001a00a407c827109b2134c81242718016003401480f909b2436c005800d005203e413884d923a509c6005800d005203e426c91d1054216ec16582710fea1e9426c859d1dc2109422c95b9089246fcafb91a89dc310f48da40f981f24182300c5291e0e1e543ba40f99e0616742cd8f8f0c0203e42ce85bb205e416421282a1059609c43fa87a508b256e477090569e0f14a436a85209dc31124234905a81f342a481d908f0cfe0a8420b8427084a1fd43fd852b08b21e9443687c12b724224207846909ea426425c80f9000a0202300c43d21521344851441785425742004c59d0b76166c014800d00160f6c00486011dc2105c7cd8f8d1f3a097c33f8f070fea1e944368fb11f2618743f985e11f22103c27a84b10a5a3e5a7d8c427084a14ac22c84b12b7213d42078f909e0f0a8446f44178b3a16ec2cd83db1f6242a481d867f04be0a84783908900b2105c3dd87f5010202fc13844178bc21e943f995b9082e1164212908e9e0f0a8433f840f09ea237c80587f5211e21b47838426a01710ec8514fb18b3a16ec2cd8fb108a240da7d8c44905420b2c13887f50f4a3ec484d843d2122109423484592b72422a7d8cfb1087a41627d8c67f05420b2c13887f510da1e9421384250a56116425b84b1000a13d420788b108a2421a783c52b09613b862dd8f131dfa3c54770867f25d61fe445b86a50dce3c1a300c59d0b7600a4006800b02523ec433f90f50c023c84771900b10da2314790867f25da3c7a805c4b70a56109c319c43d1e39180633f812907b6402c77c8601096e14ac2138ef10a5a3bd2300c25f10ee1eb443687fd118a237c47086a70d4a18043198598a017097c80596010cfe04a425b852b084e3dcc2968f84a1eb43d488355b98bc201641fe55358bc256e287ad0f5054632f287ad0f511921f54afe50f58b3616eca9a867f0b3a1a9437090f510ee1f5cafed2db0186310a87ac67f025212d425b84f50a56103c2138525032a05443e887bd21ea1a0c87b50f58d0610f487a55358cfe04a415082730fea) (ReplayFast.packedGroup 6 0x18723b6c3131c1e0a7c2cc822d0b8217f46b480370066087c09483e7109a1f5c399c73302a51d9e094868915fa0d0417747339ad207646e9467d9ad2186c6dd461d843e357a30dc1d702a508b6116859988c238b2116ce3f045a383c14f85988c13345c68f8489155116666d983f18bb24d02116c4110b8208b42fe83f109ee012410f803b07ce213442387c30f5257547138e0f1aa63524033930287e310442e0859907e2363c01d83e7109a1ff41398db287e3170476984ef07e200c48438d3c87e317041f883e7109a211c3e187a90c121b849ce9087032a1a0c69e45998822087c2678d8f0b3200f46e94599899e17041eb83f10b32186c30e87f304be09946da461d899e1a241878e508c371fd41398dd28b33186c30e87671d5908b62fe8f871bea37bc2168ded1f2235ac2248dfa843f13341168733043e170c20885790afa19f426b8e61053e166233ec4cd043e00e42e18e1d0af215f472c829f04e6378c3fb87a90b860fc4304422d9c3a385c10f85c304be3874266814308220f5c1f8857d0af615fc2708dad1bfa0f8c9a484c527023954090801d002e169c33e85ad08523adc11682ef06460a322cccde31a6508b640d85990c3a3b7a10fce1d0bfa354410f84cd028608b42be876d0af637046f48d5b1d0137062668143045a15f43b6857b09c236b46fe8d5b87c64d249c08df1066a169c9cd421f9aa2387426684110e663a046e685c1007617646d78e610286356c10f8e4a9aa33874266841109ae13646e08e911c8a35442de8e8c9aa335440168143043e3964725d39d0546066c370938a9c8b17646d74e1d9c3a13342cf93810bae391270ece1d099a050c7be8e459c8a3b6426c8ec49c8b137c2698ece9c3b13342be857b2b9e131242ac8550ff5381e0168d529be31d7c2bc857d0eda087c38085229bc71b8428f44118afa15fc70e84111bc537962eb83f28c5f0a842e1958f000a18ba6d7c04301a51a9626c86a49aab076c3948d769a8355dc13946878f7a1f421f8c5e30bc237942bc857d1aaa3c041f88d410d0e050c016821f1b5e04a47364daf8afa15fc6f884111d311a1e3438d55061e363a343c5fd0d0e363c703816b21111a1e3af876d0bfa1c041f885790afa050c10f852687e31d7c2bc857d0eda17f41f88f6d07e21a1a6c3c29f04e51a1e2bc857d0a4e164e35d852087e3355478085e11e6a3a647228d871b5e1a1c09485e31bca164c2fe819502a21f4c3ea88491192392c75283f107ce39d21f8c4eb07e1392e2c985972bb10fc63af876d07e23cda6d7c5e10bc6133426b84d91cea0fc475246878d0e00e46d74e458356381a343c5e30bc217f427b803300761a1c73a8deb8bb64e626aac5e30bc2177c116876d066a394c6c38e451bd6392c016939b1aa9392e2f185e11c8a37ac116876d066a177c9cd8e531cba361c2f085e31bca391472581270af215f46a08e6d8a42066c2f085e30b26165c2668dd902a239d43ea84eb119257647524e458bbe391272ec22d0eda0cd42f085e30bbe087c79a939b1bd5394e116876d066a178c2f08de50b26177c2fe814309ee36bc14f8e07032a06ac6a0802f04e61fec3e08e451bd6020c02a828c9c8b15f42bf84089a8315f42bf8d5508223502703c5790afa381c27785209c0f17f43af85790afa1db47b64de58afa15fc72e84111bc91a1e2be857f0d0d377695687ba9b5f15f42bf8dae9b6b0c3c6da4dc581520ad26d5c7c310ad349e2788d8e8ecf15ec2bf80ab085113de3b3875f1b1e13dc6c78d27062e36ac76f8ed90e5639c26d5cdab0e4a1ca41888e6e9b573b5c39383111cd9349e6c7875f1c7215e43b6857b062e1c047198e451a4e383a696c16f019d349e3738d2d0a92349a230c4e50e6500de8da91071c7236ac01b85c11e1a3a3201bce39220e36ac7d88ddd1e223b342308e071b8a15ec2bf84210c363c3474680371ca621141f384d521e9394e1318e529e1b13b47864fb1a20e38e48da8dab1b8a3ec47888ecc9b8b15f42bf85e30bc237127d8cfb10b86097c2bd857f1ca6186c2104fb188c246a43fa8fb09ca70f6c3f986890cfe394c1878edea36b114471951a985960af470351079c4210f471f445b825a0bc21fec45b07f939c61888e70a1eb0c5c76f427f8bc6015c14d827e9d43170c9794dc59d4210446fd4daf8bc617846d784111b8942a61ed84d515a5366e123878b28260f1a6c3c57d0afe178c2f08d870822366a84dcb830a9a342a848c48901b6526a73ac57d0afe178c2f08de9082239d2845c06701253a962be857f1bfa104475250898ebe1db479b50878af215f481bc1ab0a41402ea1586669efb0fc410f8f7c9f63170c01a82749f2315ec2bf933e87fb017c2f383fc9aef19fc6bb92da9f0f1dc43af85790afe19cc24e47ab8f5a1eaa7bec5790afa14827b6c7010a4d3dae9d686ee9ed31a043534f4f8b3a0ada79bc701276d3cd62be857f0c853c562e58afc9e2315f42bd857f0846108400e84f98b5a132a27bc3110e8111862bd857f016a18ac214445f89f213dc230845f27d13c362bd857f08461084006859d255d2c862468b209e1723443774f058dc2149a780c57d0af61b1a6bbd3e50d4d35760b781fc9a6f0e9c39f4b8b81be533a472c58911c750ac3344835a88620f23abc40b08121cd6005859b25551cce34793808d9b)) (q (ReplayFast.packedGroup 6 0x39c62938e710a5157fe6e282b5015a0452afec129045957ee2718508abd70e445a853ff988e12046204e71897657e23a7d47127fd05fe120817f0d421d3c73855d98296079a541ca8309022a1a6efcddf0dd5575e325849eabab123c2428c4eaba71e0c2c555d1817a2d32ae7c01d002e03ca9fed3fd0b09572617992e0ab87064c19c55b38abe1612ac7c3a129a5179611a87790aca53fc2f25579830213eaabbc07f266937766ee9106aadb124c2438a82a6674ccca04556980b25634a9ccdab0101329e1a5833d194d4bd697a819eaa5b15941c890a08cc3121c1208660aa470bcc095551f8186158ca86432782f60c9aa86c23b28830e1ca2054478f16511c42154f98f0653be12087e0a9d31e1c2c554e38f0e160aa6bd20f0461533e2f094ca9167016445995b6a9830db411854bf8d960d1437746618f0e19842c54c598ac23162a5cc13b046147868f08fe71fbe10d47f054b78e561c9c9034f719f123dc421e8ef6a93f55a429454938b461684abc549186fe1cf2a41c5e7080151860c98336a8bf138c1f65453807a09caa26c017011d03f6122858b254a03f213ec5e704f9510e11c9319872223c20f4c115263204620f3c1e7040a07a2a1ac7650eba57ea0f1c20d03c5504e4118326a7d3181c03986571ae14f9627a8526a7970d8c18f53bf834a024a9dec78527394ede1468f7ca75b01bc146539d847e5242981c0a726054e4e05580cca1e343c47d7843721f54e460328508a71735342935381807e4b929b9c1cb06f91ffe31d8d108c0f01cc145427f8bc609fc3ff8606a59f1e1411f92cea6df08fc8d4520f8446483c171535380e2141c2074ddd805a37729a4c6570939429e8418d5f214d4d1e125849d02394c6612c849ca62b1e0c120858aa613002cad947b38f663962981c1ef01914bee31a8c4ca5e711bc039840ca5cb029c0f780d0a5c700349de52d9860e4b82969cc4b069630ca967d57528a60f0a954c33f15ad4a7e27195f8a41f0da405894a0a36b0da415b51a987863c2e785883aa11308fc8445107a7fa162a87ac24721113fce7f990eb84520452850d3d52636210a844c78b28ae210a459c8b30101239e11a88e6a10f04e4265503788d619ea7f9c59d0b361dcc76f81151aa6039432c4fed8d961bba7f5c069270931462448c509f634eb42c54fa3837e0de27c8c63517653e1e61d8635187d3df607282e28cc3227445e86609edb2e845d98385173d3cde7f684351fd53cd6072824b02393c4678890eb087a3e8a788c44f086a3e9a786c4371fe53c0605480cc919f1b2c41088ce9d1f3a3c0a94edf842e088c08a4ed986f6553c0e380d09bbb015c13f8ddd01013b5e0878ecf807e0332766cbaf0c76303a762c46b245d3ade034840c9d5b2f941c98b369d4b092c08a4dd9824e1042467c8cf0dd511862e08dd880c3118403042ff84da0bfa750c5bf2bb135562698d549d3316f4ae9417f8ef205fa748c2a32b1d2d762448b5c9b9f19046e74e81aae6473a73ac48b29d10f4611d83d09ce31df4a8f4e6f87124c22736c24329053996a8e93189a9308ec6a44d27848a349a32ec54d0cb9398601a95d69cbb00e413942d589a60b5272cc5c127e902e61db80b881bb097c06e4e558766570a729c54d2899394612981ae9c97037ca6b4e478372524a71fc243297538b611e94348b0f15c42c34e278f3a4caa6a6c6dd1a9938761c6945a9c2f00bc7504e0f85364aa2555c38b155537f627393929bf708e4a5f4df5849e538a569c23b29710f561ea8ad291c3097c4704df186861b2c98a48438f16210a6f7c043268913a627495229bdb039c9df43cd8f260f326f4c57b253d378e10b82230235374e85b902d09c242c26e6c04b287913de26c84f69b8352841584d878b8200f46c34dbb8ba21bf49da4db58bd217ac3ba43278d960c9a6d9c0a9014a4b0a45dc7870c6a22eca964daf838215026d6c5a90b42183a6c7c071081535de110821903f535c62f8840c9ad701b41184b6b85462daa6b4c24b01c608c26afc4db09c242826adc3ab052a0a447324d5787560a4c6a24d538afe039c1184d51847e06726a6c4e52ad935262a6940894bf08e4121823f14bd34d669a844b1a7b10d490b4d35a42210e49074d338c9e16e2693c0d9092654e49a94d1784761e2ca7c4b278f164b62554c6370ef6199a40dc0a9056d1db63ae87650e751d9e128927915a215eca8647338f32502a32ec1b50cb919f611d81e28cbb08ec0f2461d8472530230dc33f067a2c9a2ccc7832abd13de01c8d7688231a0417742d582524b8a116c03925a609ca01bc0371c2e13ac69381431ef9087e16a8b88806f17f42e0822d0b32383c32e8411053e13dc6dd8d69006e00cc0eb821f02524fca27bc5c10bfa13dc10f803b02520f9c422884d10321f5c3b3830d1c8e186c6b844118cba383c2cc822d0b8217f420884f70bb2087c01d812910360f9c42687d71b5e353430d8d34882319742cc822d082217042fe867d006e2aa46b48d7f1aae187233ec5c1043e00ec09483e7109a1f5c3fe82730cf91976707822d0eda0c4c32e861d15520c4c3b68599045a170410f803b02520f9c42687d70ffa09cc3994aa98af215f46c784ef206d197620885c10bfa00c440d80371ad219746bf481b806210442e0821f268e354a30ec5c10bfa34d469e80370066) (q (ReplayFast.packedGroup 6 0x32f2b7cc18727754d2667b8ccf17024d2468756f797b62fc4a3d8b38adeb1adc29456f3ac8a53f408e8d532ce15bc68d8919b08664722b77c5290a3e062428456eb8d7e5baab76c7650eba1cf4a1a96eb8d624eca65bd285196d5ba65f886391745239e5f98bf117462fa459c8acb11ce2f0ab73ca1d143e4ddab72c48119d55b8e1ce81cc9dcf3b9c15f8ee2adc30afc7d95163857a458a82bcef920ae3c82b6fc05726095b7602b96dc85bf0b7cb3756dd8b924c16017930504e55b6e29482512c7d5ab634d96acadb317241395431847650c2b6bd0d105963f42661c7650eba1cf4a1a8cc2ad9749ecb6556d58d7e1772b69c6bf19855b4686b9153057e473ab67c42f0882464a8a5d149057e432a866d0cd057e452ab66d19d085646cab3fd6c516da30cc1c38caa91cf1e04473527ba4f6455415d90d8a4fb0b0493e915495772aecb3f56cba28e463c15f90c8acd71d943ae966a9dbb3b7456d56c98d7e1ac469956c78f0e238a41ac789106a516ab62d6c5071a0e0c61556c5969a0e045b156a984725aa2b1fd63f035d4aa676e92a915c547d67f3843123e95b0e1ce837aabf714a4870d5fb0a4d2afe90482cb21c12ace5598abea8631e1ca18567fad0a59fa140c78505020f1ab60c7730ee25afe09c84c495670d2c55956bd8022007c0685431891a18e4a1856298eca1d74b14534996364d246244ca5a50a342230dc61b194a0d2c57c52d3a5a62b724f4c94113d15aee0da854d0cf95ae63c483c694173f5c3738fda9283282c1a58940a8571e243335379a6f24172332d4e328561992a2bd457262d5ade099817285af0aa416b56b58f0e50c2805d00b0b091f8e43e87e2a9e708d4a7956b3848e51663c59458ad631d743b5969f8d6e1c02b41c8c328a9594e0d796752ca52d7e11f823915712aeeb42823f04722aea55fcb5f067a2afaa5ad69f0605330e358937690632b4c41894b4994b186c65249e993d2253a5b4ccc3070a0e445b44cc397360e0c66155bd8c4611ac21055ad8ee61dc431282b92d0602b41185333848a4ccaa2ec77f070a391ca2e8f5aa66702f49994281ab5a1bb202fc05f0501106e20d95bcac63153cb18555fab5a557ab49c7650eba5a4a533c23f046a299aae9c2452ba55abe463872c9ed71e0c7b556ad827e1322b55c1632729598e179966306f15aa6365833f2351520e02f9482ad4f00fc04756a58722597a22dc68108b51abe3b2875d0d5d5a8e50d848114192ace55b833f1565282e4a0833f127527a6505833d13d15a8609f95f8a9ff1594a7f569f8ee61dc409b94b8ad3b0964073849702355a0e0589682ad37064c29356998b5616c432c56978f0a0f0ab46c3df2d195a5609a8172ad271b0439f5691870a2d8ab47c63528d55a361f0963d2d17039c23b51a98f0a46a2b44c0e300e9329e57d833f161923a665388e8a6df1e149b75687999e343c1a58b1aad0b091c11d8241156d5a0e31282b8ac5f174cb1756818be21022875c21921d559ee071818f00e932be2cd967a96e7337c5b9838b195d591610c9644acff2c2c11a8b70acfb1e143c48d0eacf7167432c46bd8d7a1db2b1ec5a92c7959e63118424acef039c24e56758ee61dc4b39c0a7014a08c253ac48f090229d2a6bc7730ee20b7c17094d6a5cf1dcc3b894912c1e4b9ab38c06d081959be31282b4acdb02c41185651a5425944013566b8e760c4c3a05669860a0df2b33c16702c60342b32c1eb01a14c4e1769312a9fb085ca7e566384420cd2b02d60519995986111837cacbf0d2c2b190a0a6931e141a59348ac830864b20565d8696592aa50c01508194ff62af93fca8730f8c5978a4ea667158ca1c43d18aca4ccc1e854918c4a0aca9a4c38d029615a40f1530f910220fa7d1c01501da5282473c14b0ad2030c11a87650eba0d140bd964911ce1a74a484ddd8c9a4d2204bc049012d1f8612095d3113623443c1817b0fc2377499a49d78ac64c3a17dc39b05f63e8a4a0c941068a275a7b5d5d30d923daab2dc49b0ce959664d389a50b71595e17b9412a5e717c497956558bd2184ab29c16701a159460ac81aeac5b0914244858a91e308e41c888f12b5a58b2b27c5a70b5a1962b26c3a126c158c62bb8e470e1a58c20f1c23503c60f0ab25c14b047e0e442b588f103c720ec41f87db0fca078ab24c17b0d96377ab23d34101a6010c08c5413866a0ccc0c7828a8f73504c3dc564584520472b21c64b27fd5906114811aac7f062428f563d8b5e1962357c6af0e7558ee0df839b05e60de2b1cc6c10ed958de134826d066558d63128dc483c7078c0ce56338eca1d7469b5631910a22b2b17c5e90c1d34ce3298d328a5f14bc232562d8ef21a843754f0da4323c34909562b802600840685629874e1d02966d2cd1aa126be1f183df135e57e44ce5599808e05ca76ecedd2b3137766ee8fecac4f09b41f1869b0b7124d649a89370b71589617b8334ac4700fc049474985ee5212378c26b04d23df2376c6f10e921bb2b10c6c90ddd587e0e084c8ac3b1d743b586b90e0158463be9610ac3707040fd56198d421cc2b0bd5d70ce958560798230ac2708ec53356118ac2160ab07c0ad056958362408cee90cf391c4338e4aac1708842844c6d98e2120463656098016005412580d0ac0b12046625601871e0d2c47854ffa9fe3d6a844c34b2111) (ReplayFast.packedGroup 6 0x478a94bc28105be58e4a7d93fb252e5a7494c5297807e043c8f142df8eca1d7416f90058bd21cec35f96ce8be75b1ca7442df85021d943ae966b2e1e0a040d2900505be022cb5893590ed617cc98f96e6a1af448c14890d68be70a0404482510be651c46ee903c85bf0a04044808b04a21dcc3b881072cea08c416f826727b6009c56c95da85bf0a0494b810f0112022cb5893590ed65b5416f970b2dcf5ba4644d70d06860d2464442df8eca1dc43ae876b04d239942f9947105be1d24abf86512cb25b9c4c28a210c0a5b42802c2812e1e022404581a504a21d943ae90052cd755f439d500585023ff494b8281021e59d4b359004ae1f1d943ae8c6d0e754fa62f993e8ae1b326419d8cd0ae174c7c19b9709807e5902b83c29117454a669fd92989ae311bc6b85299acf24dc2942c295222d478ea7380d0a00b45dc8be90c7200a445c14a9704a00b45dc3b287710eba1dac1348e652de255fc32b9285143d2c8e1a3834916453f86224842f1fc13ff68bf9171089e3f1a7fad0051fcf3ff42208449085e3fd27f1cfe71fc611042248fde9fc73f8c22791e29fcf47ec8f584431fcd44b6896829521c94a5e0878674a457003c00b8092a2c74a5cb7f9299057a3f62401c5e90ba6184a155d14f1fa20aac86842a5854a200c41d500da212458c8134ffd9ffa10c4221922a9ffb3ff4215900cae0b2fc42468beeac9f004400c8092a75701a46b8535d833e1f741df510180ce5bc2855c5570ac6346a7cfcf9f058242aa81ed35d2de140d681a9101207940d626a84e120694de6b27937927555c0e223844d23294156b81906509b64152b81c4df09ba467ab6dd0d123760a5488f4cc387464cea140c28119865c141408cc32e065ac4b6d570589360462b81c66d02315c0619f8bc4a2772de42418b80a167039408a4f1f9e3e42cc15082932275402e2f98288991f32341a08b0a961b323c1a08b0c977f1e1c8054b33977e0e0c59956e997b62fcc19f8bc2ac532f6c5f9834b15954ede79d917d0536445a661d66b19853fce2f485d50c25330e9db962904b24d6414087650c7a046476f8ff3022a11fc07080e301ca59bcb7896c32caa505c66153b7add25c043b2875d276d5c0630b9652add32e8c140811908fe4d64b7456db8eca1d743a0873b0d820c54b6d56e98c7a2f6c5f88bef048e5ba486c8fd9058e230aaffcc33164e311a661d67f198544fe2e1805926093e26128811501ca57fa797d13f1f120a64797513f85460a5c89f512ba256438cb808f20a25744acb8082911e5d44ae7ab829322555c0614e829721695b8616596e0adff4a5c15f9298a7fb2e745d68ac3266a2ec278bc23b02964ff2773cf171dcd5b8614996e09e2f0b141658f16a0e741cc89f910905263e22839d0731e420a547975073854241cab7ecbe717de121c5f8411781ca045aa15cbdf16860e345d64f8397b62e8c1c68b389187230ca2a4c2d848e08ec59b48c3918650aa5a7cc37169e0e0c6164f2b858e0aec7d94f1f9e563c7c14a8f829f733eb41498fb8adf70a74149912c9dcb3b9414a8ef6a2073eb414d8f9ea167440c14d90b2abdf4a849dd549dabde173c01e949ca0e742d414d9108a0db41ac83984d520d95bde1a48343183d5bd614e8f24ad6f0c84b5b831a9eab13549cf4f2d8b9a474a793cf27053e0a447964f279e4e3d52b79d38d173d5bc62f9828aadd7474c27090629e4f0a54793520189ce5a528f2d1e509c2135c90051e5a3da13648f2510189ae4402b6fc2932dbd58ce86c90cf085e4342a0bd4171e9258cc78c5417adba505c85656dd85420a4c8915653997a2dae5b58f49053e3c62b27d64f2755416682c905f08664152b27c4d909c2465aaedc00f2bb558ce15082951e4943b633f86a6a06343b481884d921e50a06b2782810bd25c0c30a86b726b219b4326963326825914aad828b2ca55b4e7a58f19057e3ccab29c0f50ed60cdcb69904304a2594ab69d17f222e3cec86382932db95b3e35b8614ad93445c79d8293218d5a367928f1905223ceab27c2810eba1d9430b93b78d6e1cea9a4d1bd057e453a140c2810eca1d7439d864d2c6a192432386bf0d624d04b2c96cb074e58acb5e96ea98db1b04b7a42818eca1d74b7f96292c565af414096d30ed90a06b5e962b18da0a0424e96c90ed90a06b1a8c6d0222042423f93590ee61d9431e84972c9e32bc9a0876d0502144c65b837f062a2c3c03085412b7a5bc46618cbd053e0a8c78c4cc3add25bda65bc76511cf1d743a042818d6e1a74b1c935926920a04b6583090a4a4b84b7d88e685032e8c6198c4b25a62d7c302828098db58a4b8096f32d1a59143b2875d2c565af4aad93b718da5c149bb4c6dac8a5c04b79968d2ab64edc9a0970726b253f4661839d2c6a5b3c9ff8cb718da5bf4b6882a921720a847995707a37a3d0c86891bb05425ba2b67c75d2d9b09642c85227a44e5b3cb664cc3ad7a58ac3b28cc32c6a5b2cb618c49188259fc2419186a76f1dac2cd859d286a32bcb6a839d060a206c19a93b6ad1b5914a7e87731aa6092cb4580ab0cae5a343b2875d2d7a034402496d52e0d5bce3b985f12de6092cb84955b1ae15c263b985f12de6092c1ef87650eba5af4b8197079a665c16358873aae071d943ae86bf0e755c063b2875d2dff318439d56fd97ce12045f756fba086))))) (q (q (q (ReplayFast.packedGroup 6 0x565633f81292b290d961b283029657092c0fe410591d22caa07fc0ff041204123f4c3b102f61fa2590c48116415f2e1108378af931dfc0da85592be153c62a484150a671624a788532a57310d495c57c7852e0a6c37757c58f3a0f2a999c48f26655c863ce94c28cf3402c4278678acdb0ac4056966cadeb0a441498f3aa9335bd488b48e38c821e1cb90849311c54d7e3c3972109264d7a8f2c237293141b68f2906caf875ab4afc54f7847e53da177c12d05dd4aa63b59101066d3b769548edc8c2316ac2d18610af83166c207460f8b4a1674307571184d65c42bdfc6071d8952e61dc818b29725ef636b8334af770bd419857b98eca0de2bdbc5d328414b363c2817d259a5882bdad3b30ce55ece24a9506af6311a47f557358f2a19da954c3bd255155ae37e94448fbb20ec468887d0fb60d2c12397a10f062d840be96210b321f74ab585bf00b25cd2bd7c33b04f6445aa74d4e91f1e076c7e457ad809a4d12bd5c26301321e8a343c1510d0e020a6a0c5cd1a8243b2bd4c12909b219fc25b54c98b860a8470b94c91fd15e9e3ce8672af4b181c07885f8af47159411d8b28af435c8498d96b8af3f070412781fc910b15447fb487b910a21eabcec3bb0caa1dd2a03c23b280d5e6e18492e0af3317b420441c583920712bcbc0bd2be15e5610d8e2691e30cfc478579384a60f3abc8c5ed2b555e3e53c849118155e362e886c280f701ec67d41c5838a009abc5c47508ee1dacbc4c2290a1115161118544aa1311d423b87652a11522e0e5948a8e2f1c5c38d85b8af0f039c23d5783809e4ababbac0b3084d008e008802302e54bfe71e92ff2f065dd2bc2c04d01a55e0e22284492556012c6bd4621809602ac065441d882e3742051c5770ae6028c310841caf0319fcbb9886d118a3a82bbec4e31ab15de62768da2a5ff5dd497f85d32ef238f423f86752ef95dfe0348092aefb197c2ba857119fe342428594a2aef7005c0b95779aef235f42228d7aaef3112471e52ffaeea174c71b4e6ba5fe39aabbad7751c2950f6023943caeef1ff420b5775887e38c2208c127064a1042bb9c5730aea19fc25857718f9e4b6abb7c4cd29f50fe62bb857507f15db614f8e5ca83b5074bb5c5730aea04a425957698f4a56321fdc05907f550f60fb943c85df1a2417754478f260f2a435c0df10d51ee612394468247049409181270f715d9e021806701215d961dc86d70ee95d8e3cd849b260103e605a80f8aec3126407292c90bf301cc2fc575f874e1d0abaec60d0c1616e2badc6d50e015d663cd864b0b22086c23d57578022007c0665281a5020a3aae8c0bf2ba117e62fc840cae931934964974905c95d562d2859d0c2955ee2e6957aaea72ce403f8ab8a10b428c8428433211d03a600a80e9051a4b22ba5c67b2e961092ba8d1cb235e10f47ea46938d2e1a4c3ba574f81d25d361b59530ae9703a4961574981d20adaba3c5ef05195d16346868b0ee9557e12187852abe0f1aba1c237072602ec0f2574184865cfe1c783c4ae7b05740b693dcae771e54980573984860e041e2542381be508ab9bc3912d755cd641d883f10fa227c5b0962d2b6e4af445857338da61b442dc47dd868e1f72b98c799281d5cae121972aae5f090c06d87890c7e122c9e0572d848601fcb95cabd02055ca624a864b2e4f1e6c33c47dd80fe55ac3ee9316ae4b1e64a6157218f0e5c82b91c78d0e7520963c084932e42226c44e88d1117a20943745721848a124c2c5571f874a4cea043c78f0ced0216043800101095c761cd954ea50b30cc1a48c4aa1af4a1486b829f053242b2b40c4092d025c6e2fa8774ae3345ec8bf872523015c5e0e882e90cae5a02937c4cf09b649bab8ac16102ae0eec9ee8231037a529ab89d247004e4f7403382e8ae2309a4175570f97c60baa5cbc243078920363208667101a0b6a435c645172e21ac16d48178aee0ecc322881705b55c3655e8100a5a300e413992d102990bf62d985b505fa009ab85d1952372137482d56e98b4e183ab6ac641114d519ea338104934b26944d38026ad9f169cb385055a0aa46648e684e120bd5b1e26e9196ad870244031806908f54a168be9285218d01b6207806d10015ac60348090ad3346648e084d720bd59ae02783ecaa8b189c21054578eca1d643395455848e515a71cc7650eb219da407c60d0c164cba102c38105521e24320820505b208241079544840b203c99c882b106e0d84102945490d721ac40a4037806e38e2b1ec7950cf105562e784d7025256220a7c1550006053ab1cc5ed0c2523963c3823b11c9589626e84d7203550a62f49428966b0e1459a54e983b20774829546197a22ce41c18bda95f30d1c19d8af8979f2cdc5f2838b179d513e1c28b98a7231e1c3be8cdea64b3434666839116fd13de2e684f6a533091ca2752978a8e4c928f1c7152d85299e11e8a66a07b1b64b124327868a0c9a233c64508cd39862e48e608e931b643a442fb8e320bea802c71328c53b1636e94608c0f17e43034e658c463b1222fc57708bd07563bc81d482ef05ec0bb42df80d24e42140c7650eba401414082df252e069404591e32d3a0224b58963929f609649ac87730eca1dc43ae876b1ffa40f4085849b04621d0439d8309290a399490796992c7a1d9cade9370a07b1dac81e94732dcd478e12c810f2cea) (ReplayFast.packedGroup 6 0x2582c10c3df07c211fc243968b1419607e8b89175086a45fac0ec42b22e9606e1ef83e1093a129cc0cc0e708f9605e39698158e121c1c4fc49cb875a0ecc7ee89ca8cd31e243345813945a27d44e55811817a349ac07c7070efe1cc2af8c0bb2be1089e1138774a8a7173ca29580d8dae0ccabe5c1bf06e912e62ba857309715e863998a0487a31df41e857899fba2702bb4c2f306660cc43b197caaa9b5da4422405f8bce017aa3ac7630e7927ae4f595f9148d0ec61d883b31375219e2a48866a88f5e2423e53e78d821d0a9e0c3df07c2192c24a847494b328d452c8974a51b0adca254fdd9fba05a4502528b8f02036c245863f0c0a4f0262dc253030e316c19a510387c20f8c4f7948b14293ee603f8ee89487440c1508fb893cf279cafc8a42923f242cafc891ea42f085c1e751d98746511a52ad1d914aa1e1c52d51d98f021e0c5294fdd87ba0f847ee9370a3ab0e841e44a59a3aa29628ebc95d2bf225aa8eac54d149d28fe1f083e31f1928f631f96b4946b28d42ac8565149128d64b7854b12d9281e0b784f293eb195c1ef83e101e211f24efc221043207f24c4c3df07c2192c23e474593121d14882498985760b248b049478c9611d2473c3df07c20f8c5068a150a9e105492584ab1426144c28895f913d247ca3f3c1c12a2d1f762b3854f149d14b61ee83e112d214b49b8479f87ba0f849b8452d8a5a070451b81bf13ea0f741f087dd14721e7c50389ab0a920e0469a921e8f3f534c29682230fba28e40e08a3707be0f843f384770f3e28923f3ca3b0a5a088c3f3891d0fba28e40df89f5038228dc1ef83e109461ed4c0647e78fba28e429681c1146e4cec51d89ab0c721f9a3eec52d037e27d47ee8bd7147626ac47386390702463a296c7dd147214b4473d361140d14b6a8b8a370a5a28fc2aa89888a5b47544a387dd1472093c0fe81430a5a1d0c11f83df07c66042296c7dd147214b401080130f1228ec5eb80cc919f04ac38a8843861e1cfa3eed1d5128e210c47389f52a4604ac4ef935b140e1f743a1878b0d3a1adc51e88cf23b1239e42188e726b6281a473d517146e15243c59517146e1c340dc83af23aa251c4218241242e15cc51a9409112e220c3d8947511ce475a90bc3df07c605ec0be980e946b1c340dc83af048215cc1ef83e30ec61d94a048897110651d48eb87b102ea05f42848a34a3af0f7c1f080d508fa10545124843aa2e28dc51f854b108628f4b988989140d210e8eb89f52a2e28dc51f854b23aa251c12085871146210490b8a07070a0d2c42152179132231c90b50c181e2430290bd1d713ea545c51b8a3f13560e24aa6958f1475475ea8b8a37147e152c8ea89470482475c5039731147a161c44d882323b24a2c9f351d985da0bcc19389dea3af545c51b8a3f0a9626228eac24902c607f27eec021002603324c4ca3f13560e3c31d921e8fbb0d1c4c4452d840207fc0b18233049a092c1278947140e247451c852d13ea1f747ee8a3f071e26aa7f8c2f32f793f7651c89472a4604ac38a89df061e0cf439f878f2f4228ea3eed517146e0f741f087dd147e548c4ef833d23aa475c21b8fdc8fbb0f741f087dc8a5b07fc1278a392a2e28dc1ee83e1302614b451f87dd8a963fc49088437242d14b6c0981ff049e28e41268a070f16092c48e820102c6251c9469517146e0f7c1f0852d13565ce441f889f0fba28f43c6873f0eca11f4b168a248fbb20fc44f878b07be0f841f190890fba58b423f8a352f162892296c3e107c61adc51e834b2142476429691d6b02707fc1268a07070226aac08c69d0d6e28f41a596491c02603e4ef95f91469603686089c4b0171b5c19a8219202d60262cd85a70c165ed2c03c1bb02ba07f234bc69709856016a51966b03f5600e12683a103f960063db9514a7974f2c19050f184925542788cf1121e15ffebd292c2ac370924b0d57fd8eea14d4bfc57fb98a25ef2a05c79d28155fe634984c8afef54b459c433985e60ce2bfac4990ce95fce2fa86dd2b555fc63ad94c2a80f06cc2b183870186501abf7c48717cd5c9e24d97269eb70e147ad4b878a92158c2ad8b86afdb039c24c811aa8d7159411d946aafd702cc21456158c520ad2a60c53509e54eae32593aaa89f59ccb0a4c5b8eb64caa628c32b29812dce35c85dc96cf2dcc6288b6707223302628c383289d2a265448c5118b55fa634784c8afcf096408d57e5aa2a19ea1bdc75906f55f8e36b8338afc312145fc55c381ce038421242f18d020bc2156cdb301a1001e1aa800705593b4e2e78ed2a5eb05f497a8b60a7e30394174400980120fb293ec0e70c9612644004fdb8bde229243fc6c902fa122c31f80db08ca21fc27d48a5830e4eb23f7d3f1029d1ebe1bf927d26f90b3616690d9058e3f62256cba3150201fc56e42638dba570a04cd1d31fb60b148ab402b80b217841ed802b0b7a098c04c861f114a1fbc42887af095a56327cecf9d2b195f7eae88a80afbb176406943e9884e0fa4bedc0f9284a108abecc28d109e01ac96155f7abee11a4955800b001a57342064e859d0a1feabebc6d728e5519e121838d0176519abeac2f327ad239624688e4afa706cc1c581e4af271e64bc95541aa821f7abe8c5a70b3e1852be7c69506055f3606195f0910f18e48d94869882a1c340dc8e470a66221c104886908c9)) (q (ReplayFast.packedGroup 6 0x5bc50a84150aaa42347b7819b23e506660e78198842b036c06c9812833b1e6c24d867683330f741f0962b26e103061ee83e107c60664511819d128a0304a4584f30286085452696a51fba0dec50240c1928a288c0ce85650efa08eca048899118e4cc444b8829039e066426683c9140a0e44a96965f14021c24be98aab278e377c99680c12b2d0f262b2877d0476502444c9331077a3f741e4814308ba26f422f95632f8a243cc0889fe88bf0dfc0f380c313410f261ee83e309e50dee2b2877d0476502444c933108ba27e41cb80210b5e0f241e582b5042e0dea22ec38b27890f0e1ef83e313ba57e451342f187be0f8c48f42158efa15940da823b2812226499897371fba5aec1c98a0506fe085411d9409114615c44cc83b301b24b5c3f4817d135d0856ab18904833b25140ce8a2083a716049f2419d8482288c3be81990b0215c41ee83df07c20f8c0ce87d90fb621e444d9315281211fc279816f0e8a28d4a4595170a7a54244b082210ec6259ca3f850908ba2d844b5419d83320f7c1f1819d2bf2074a0cec19d068a27a4aac895c833b09041ee83e309e6050c0b7819d02f625720eac6cb064e0bc437541d38b02149a0ccc69d0332254452e82410f06074c3f38a4f03aa1524a0441d5913623440ea834b2ab228120e9c19914ba254434e897503a63f744e8821511aa07541a68996842b1e0c12083df07c20f8c44f8d49262a293c23f95170a7a54240d882210ec628cc72a850902fa291a0eac78307be0f8c0ea41d38f0609041ef83e30696074c0eac6eb0b321b2c4f541d391aa235c44f88411a920f0ca1c83831405066634e845f03323f7412381d3042a24c43a2834b03a908561f083e3072254b42b28ddf06961c0c383853d1291074e1f083e312e60e442b28ddf0e061c1c29e8a4c8333085422f85330efa1a742c083e107c61cc429e8a5903322814b4293d51136226445188d1118e21040e98973149a0e44c0741d383a624c43a2834b0dd5074e1c89319301e0d2c4a4419987c60f8429e877d0d3a15c42f2837f0dda1d6c3ce8199129e25244988939129a1c1c6a4838b0766190444b88a70d921b2c48d893a83331e741bf83e307c214f43be85710482502444b8899118e21d41c581d30332293452d87070c6a1cb20ccc2412812226c468875b0332166437586cb13b6246e1ef83e32bf2598c4fb490787be0f8c4dd95f9138d06663ad83450332241c4de96631375241e3ad83b325ae035406f929113e6598c4ee487592e625644b689710e8a0ecc38396d48ddb14cc4ab85330d3a179449b837f0efa074c9a893a110ea1bb4480897b01b20ecc96b46eda74221d4120940911361f6c37689cf120e0d3403f819e8ddb0ecc12094091136234434e93a110ea4b5c06a80d901be24b448d834d0dda2624302892a90eb050c0108013032e032c77647318b021cc4a8b8a59126e1a743818ddf06fe1d643be85710482502444d889711a221d41c883cb140921d63b2870312e625641d987450dd6229c374834b0c8217f450297a712e11d161ef83e30d921b2c8eb47318eca1c0c3b1877d0ae20f7c1f083e303620884111850908fa1cc42b2893112e625644b5896704820ecc0be86c90e891cc61ef876307c6088428482170eb21c0c34e8ddf0e6228149ea8391113624c44b9896b11a20d2c2cc473186fe0f3a299c69d004216bc43a85330e623f745028313061a0ad42f2982306ea0ddc10b8759079d21d63be85810ae20f7c1f083e30aca28d449889732916545c29e824112c206c411082230ec61c0c3b283af08fa14244b3896b02fa1b243a289591fba58041a595f28e8b1914af44731804216bc2998fdd140a0ad43a285e587ba0f841f18ddf0e061c24383853d13f229344b68949072e179469e92108a670f841f18247071e4f54594889911461c0c38388c7108214f443a894888bf085434e856102861df41ef83e108be14cc9ea85832812281423f824504820e8447c933b2d162c82299c7e70efa226445188c7108214cc1208875140a0e84c0181bf302e18dcc0a87310712534c4ff4875871e5804c078a4c8a671f9c4a487070e620e241c7893f140a06fcc01445f8fce050c3be85b30b4200842d785a900260f7c49a89b304821c1ca048b2911320dfc46382010e5a18d406689b51bda092c4d481fd082a12040d88532842b1a7410a87e702de21d422f87e70efa1a7401085af1b2a152c5268949048238041a58fdd140a27241d09803037e27e415482b5209938061ef83e31c025924520ca412bf2278a6cad07d07424e9c50248758fce1df434e80210b5e21d41c4838f1fba281415a9803037e27e449f87070a960904827940905865abc44c48758fce1a7422fc77d0b6616842d783dd0b520f8449a89b304821c1c2a594092102423444c88c7086a1cb210ac69d0b0213341f184ef08be0dfc1848d9514b24274833812d1bbe1c1c43a82149bbf5e8c5948241126136563be83df07c20f8ca8b853d04421d8c3818509066a5e8c4b5895d126225cc0be86c9068a09046ef445f8efa16041ef83e107c6609483b90751b2a41ec83e8565146a24c4a8b853d048206c411082230ec61c0c3b2850908fa25ac22f8966b04b1604c128a5920bd60961f083e32916545c29e82170eb2609c1c29824b04f25841c89825879e2812c11c3930712) (q (ReplayFast.packedGroup 6 0x2884060802b036e28dc52489b30f06501c2ad896d03a6248c247824503aa162c4e488a31fba2104b9c41d387be37b4b8f8a29140a12041c09448836f00ac50d81b7140a330c50d8a2101821e0c0db8fdd140a074c94b8021002603341d193db004a4f6401083530b5e0ae44e082a903aa2404178827b22223cac7cf41d5891e0914ae980bf113a1f24a5d41d39356501c9ad8968836f03042a493d5112e220c72381b713ea074c4e292991355074e51092971b364e9c19f8381135d06de51080c1144a4a5c1e1833f21420e044d4419f895655e2015c1b7144203041ef83e107c6067c0e9802b1476294c5259297148a129cbc5402b833e074c4fa8a550056286c386857313ea29541d78a2107be0f842a4848d0b06227c0ea88ab0c7a129c23a41d58d921b2c48387b505e100ae1d78a2101820f741ef83e107c628dc52489c9064e248c2ad8571091a160c06c88e30c8209146938897113a2efc99c88a70f9210f422782d90e16040c912802b2451067e52a80c107ba1164251819f1fba0d5c31f8483042a28dc52489c91246156c1228b5d1a4e2efc05b88d2833f295406081d5042a28dc5248a4b1246156c2408583048e2d7444e8bbf0f92067a0dbca55018206dc0e9827f073e3f740ea8215146e29249c6896c873f29541ab863f042a29244b6940713650d5e5298a4b139a1204433427f836e074c13f83570c7e19144e643578aee29541d78a210182085451b8a49149627242ad848129c6225c44f9339064e22ac9ad8a05274e0d5c5c5432787be0f8c36486cb148109fe7ee81b703a629540ea8a15042b08542a4848110d108561d78a2101821064b188a3883ab1d4431f8a531496091c24081b929e1074e52a83af144203045128a2d146228a42b89297091a151c38683c30b061b2c44f88ab0c82270c7ee833f164d06de06083df07c6074c3b596ee833f10f43824123a57a3fa207ec2810ce5030651080c10a1e067c50940c188c6286c0cf80c107be0f841f185ff2bf2085413f847f128a03f409180f524fa119a091c47f262a226c4688823114609043c783df07c657e43c185710e4613344ed817b068a53bc376826100ae00b424f8327297e0d141ef83e32bf215f41e989f51312192c3a283b101aa08bc3ba86c50fd21bac09186810b7e1a9c46288190f4606dc0ea40fd8182067c2318a1b07be0f8c2ff95f9042a09fc4a2839f08fe1e0c99a852f1216127c4c480d501fa02fc4ce452f947e11fc99a89e307c249f44ee8549082a3dba1cfc47f262a225c4418865147e006c00983e100ee023c99a927d13c627742a48e4b1c8e241c4ea8fdd073e42244ce838d12b909fe23183df0bfe0f841f1978b01820854b51865b2bf2286c3c1819f147e14bc398889b112e251448b8a1513b628344688865068a1b2cabb94ef297e4cd472586eb0b7e09fa297c0f508cf25142339314842b0f7c1f185ff2bf2118c50d819f018228fc1f086032f1614bc10a80f50f0628fc23393150b0615244a44467912e219444d88d10f0625144ed8a0d02f60d1436594ef297e4cd437697c7005a1f84ab484668a5f1e0c2b892890e62245c44b8245128a287c50a83c913b62834432817b0d9618fc06d87b10a5e229a3ecc3a30e7d1d161ef83e107c61d8c3b294468e634c54ae988f88e5b1bac36589da8ddb0904883460388c603042538281303517fe2938463833e142c509439f873e180a1d6c48f122d0856c108a1e833f067c06083dd07c61b040b584f283a70f7c1f09818833f2514060819f147e28520cfc0c10d8205f437686c90aea0f7c1f081d310ea1cc42ff8745075a1e141a593bd033e4bd41bf87d90fb6208410a87912d261cfc381871511521cb43d880d508c611f44f9838312cd1cb60da872c8e8b4764502421592de272c49381b5042a1ec2398c87501821d14398817d0f0a08fca82487583a61bb406088750fb620ec43c87450e621e1411f83c690f317fc463878506960f1a43ac1d3018205f443c8875118f28141d19361124e01fc4c748758d820f741f1834b10e921e606086c102fa0f741f187450e6221d66a8814309e51cc639880c08e8b0d2c398d35914091cb60d881b912c204aca9182ed064e2572376c0c107ba0f8c3608a068c071e3c01080130e2a06fc39f84ef04022cac06645ff846a08f447e439987325f2a2f2d145218e0afc8bf4599848a4d7a22fd145218e0af47e340c18182146422f45338efa5d0498d962c804b009400d80210026269222fca231436117c4c28a21018209242cc8533048e4754502459986920d0c7ee8a0527b2503c3ad947313b514ce060850f14261f9c060877d02d6009400d8021002628542a594091136226446888c70b321a744d2863b27b654ac257c37f0641117e4b28a1b0efa030411d85652812226c44b88232672117c1bf839307223f7450293d904a60f3c3ad879d28e625e47ee8a211382287c6f889da88bf0f74060816b07c6286c279856504761a7459487090e0e440a1bdc3492a590306060837b143510661ef83e30d921b2c4f3437b8332288c1bd850b12ca36b426683d307ba0f841f187e702de287c51088f7142628542aa8635210a49c491b926d249e17fc3018e59095e1064a08445d8736544a1e4c3ad07665e221bdc37b17ae245a1bdc94501ea4f0400d8013011e28341f089650fce) (ReplayFast.packedGroup 6 0x1e7c49443758c2226fc1ba86f111fd0dd61ba80f50c2226fc923875d1302099c00f826b0022503c064916312ed0dd63d8824528b20dd4136826b22d20d548a74375937e1ec41ba826d04d209ac923935505c61d94b3089fc8f6b1bb4134826b26aa28ba1bac24528b21bb41bf837513e2267c133826b0f6a39d416182c9217d1ed6133826b05820b1c85f47b18dd618444c6479f84d209ac9aa4611937e09a41359355137e1bb437886110f3e1cc44948489145d1e7e2d185ab04ce09a430996da8c2326fc37886eb0dda099c134826b002228ac52889250e6209dc868911f2db601dc9fb82950c221cccb978a088e8b036cb9547318dd626fc37687450e6224923a2c6eb137e1bb4249848b14551cc624389188e5b099c135832686eb09b4135837506ee088c3b297108e3b290c7728ee28e170e145cb4705868e5cb2376c0f10cae5c42367c5a30b56184a0cfc6cf033d1bae1358269137e0b8c923821b0eba4d54a8a86f12a5d1b4e246866b8ac65122322c26d04ce18f60b5831e8057072c015460384da09ac1ce93b88bff093c0fd45fb8552190433586628b9f1d8c3ad8397242e0de22d9c7831fd916be2e796de8b5317bc9cd45a189fe07422c9c03b0b964daa2bec37906ea18a46e2455381ce567a297c6f50df61dd2296c0ab290112ae70c810f25ba019403192e8890334342b68b7e88cf0744231d7f328e510ae32692a887c31b4c2fd43df808a02421e9c0130e321c74bae43ad8aa615ac2af8d2485b753a49e841819fde486c0ec9078806f08ec11c8237152500ae136826b0e3e0df2010c239046e244200dcfcf2326113c8d94013934e261401581950026006c04985a10b52008432d861327b618e4563402b806e2514015851d143500de4a28181004200dc21540c18b960f9a01bd8210759008650f8021130a006c01b85a9051a0f4c060802b07be276c48b8ded279e28344e080df0c8a09ec16d88112672208c41b832911b2284c2888a1a87a700ac5028419122d0086009801b01ea024401080c11e7500861e983e1004110ae060835687c300dc1f044198f2a530a1f1c55b164d0f4e01b83d307c3287c01587952986281400d85a9051a4f3c4c289db2f5e27021eec83d077d0d5e3c59454806f287c01b83572742030479d83d3922e261403f894487935d3418d435787be00dc1f195f90036004c0498357018200ac37083dd07c645e48b88f3b230200c433f8f5486af00ac37e965b0b2500de50f802b0a3a146c50d8a11006e00ac0c381811fe20f4a01bc02b0a3628441f197d727b2061c13c83b90182006c1ee8013035a06ac048906d2896039437e80372ff60f820e9c51d094d066636b83c2804b15840e94021830200ac28e8a1b0a3628440128917048a0eb4a2c837f0042004c9e9838112ca27bc0b18249037e03340fc4181af4200aa060c357005610640cc83570056006c0098945122e02441e489851436145412285711426146c508842b1fba28149ec89c10f325e4cbeb89db03020f34a078397144625944d389ef0aba06cc060442b80560d5c4a2851b14220cec4ed93d7030e0bcc1e9d6ab13de4e344b24199833200ac4c289db06760f4a0ccc3570056066420cc51d128906660cc802b0dae0d5c2d085a9128a286c9eb97d7048e4f644fa82f3141a27bc1f08a1f0c26121c1e19459070a288a1f0c0210b5e4a321abc357130a0d1c0ccc19914090f4eb928a0487975d6c29043c38f1a5a7a1d8c0bb05523ef21d2c79907960c14c05439fadea52621abc195003616842d48013011e0d5c9ec93db130a0d1c1a08a05073e184ca0b439f80561e54995821904fe276a1abcfdd068e2612193cee720ad0bc6444949711e909fe36b833683335c9401540c181b21facba1402b80560f8c1f0948b033203042d985a104fe1b0c3ee832684ff0664178839d07c60f84a45854f0ad209fc4b68791049e06fc46781fc864f0f741f191cd238213548cc42f187ba0f8415cd1cb257246ba13fc55b0a9e2922015c02b13dd08561408676837306d42ab838d2f9906660608a10805703040dc802b04fe06e401580c1033208544b487e7146e155415c83dd246d0ae64b487e7146e155401083dd00260f8429683a1140a493c9b8945d08560334512849724c108560608199037228843bc802b1472158410a827f8c7626aa10aca3912d2074c50283a10a59074e7ad941927a900ae0dc856714421a842d985a1018200ac36183dd07c2494491c843524e9067e0cf887b110906e60158a22836f34d490c92130866487a0bac605235100ae51f8199036e11fc50a802b144203040ba854f0a5a25a41bf83a5135606e45028a250f0a10540e98bd7123a075606d94a883a726ac1f08887147505d60e98175140a4d6c4b241d3818225a41d3852c837300840098497019a1e7a0baca210f0a0ef40db8a1503721c3401583df07c625940e9888b11ae07547fb853102ea284cafc85131282085441d87db0e5a13646a88944842b28843c2821483a728843c283bd01820f7c1f188410f9a074c29295f9128208561e3823f128907560158a210f0a0ef450a879107be0f8c44588d71fee284cafc85130a12250436287630dd61a7469b41d3877a11fc1ee83e107c6144c4738a1313ea125c25589c1122e492c91884371c7d06de01594e707ba0f84b158ff48057)))) (q (q (ReplayFast.packedGroup 6 0x9ac008827b04c642e478c82a9011a065449442638dda0dd413d802b048600843da837f04da0064135801105220efc41f883710520f740468f331e720aa41ac826287bb1ed41a983bd07520dd40ca887b02c624a4aa3961b13c100ae1ee8021125e1ed41bf837504ce007c135801112060aa4486802b07360e5c49088fb0192244438385592dfe1f321eec6ed0032099c134826b00222422010c0210dda1ed41ba801904ce09a413580110c060e9c4aa895f0552443c85c827b0526254c4ad40218dda1ed41bf8267003e09a400881cf0746180c0648021102a06cc3f3890d133e1e7c49594cd1f6a1f2414883dc902b1bb41ba801904ce09a413580110c062054481890d0552242688790b912120a4c4a9c87b011a3cca40ac7230f6a0e8c30188150f96007c0e7801101921bb41ba826704d2036405e895284c70dd406c87cb076609b4134827b052624a44cd810304c64bfca9089ac92a73e84a3b8fb492570dd406c801f039e004406486ed04ce09a44cf879f299a4a6c1498fb4902b007c0e7801101921bb43da837f06ea099c134883f102a036441794cd0176254c7da89ed05220efa417c7b506fe24ac71683bf067624a240ac83f105e1ed41bf837512062444486943729491d2e15480d9102a20fc16c874b2e71254e1ba82a90f6a0dfc40a882f05b21d44a52492b8f6a24ac4d1487590ea1ed247fc0bb2a751bb600c801112ee23fc04686ed0e5923fe4bb83750f6a09b4134826b10f625f447f8953073625fc154910f22860c948a248ff90f625f44c5899512ee23fc3da837504da007c134826b0022073c05d80c913020e5c4bf82a91f7e3ecc1928fc0931725dc47f83750f6a007c13580110c060e9c4bf80c90762254a4c0c1cf0e461ed44c083a9124a00ac4c5490986ea23fc13d89088ddb1bb44c1461188a2467220cc26d04d218420bdc17b083126fe253847a937b091408049bba6625d0a4d8c99f005626c24dac561289126ce35d831e80e301c46b549af817a4ca23ecc0bb24911e4e3c986c10fb126ae4b581fa935302d431582b4934f0e04b5949a5884e189c3a049a184922c3c0fc499d8c7e18e4461499981de009a4cbc38d2891263eaad8114931b031406389308fbb07043ee49898c0e11e42fc4001800200140a844b7825212da4c2c04712f7029cb3249798ce625d63b5875d0e011be62f782690ba21be437997450c5216e24b9c5ef0c2517c62f8971a90870e9c389879110865e7a009c013301125c600995188e2f004c38b496f80265ed20e2c013038925b6009971282f3004c0bc496b80265392407c013101d25a6009973292cf004cb9e496580265c524b1c01329192586009975c92bb004caf7495980265bb24abc0132ca125460098d328ecf004c3b3494f80262b424a6c01315b1252e0098b069293004cabf49458026529a0adc01302b504be009812e9287004c9bb42ff80260bfa4a0c0132a0524fe009930a9277004c9d9493980264c7249bc013269924d6009932e9267004c951493180264a820c6c0130319009e00980268b73004c2dc492d84ce09a486b492b874626e2494c5b50b4616c42d5899b10f624d2493c26d04d2603243dc26d04d24ec2434c2bf05963eca3d8d113057a3eea20cc23f26b90e66008801908320e6404947318756375414c8db687330e643984227844a089a398c5a30b56185443d847f0ce9106620c887b04ce09a42518f1f088a41ca251c5a30b56185220cc4a3073321a443d841907311bae13682692fc5128e2d185ab0f62128c398837505a61ed4136826704d216ac37b956b28265c8489586eb03ee0c7a375c26704d209ac77396e10dd5099611d826487a308ec1e8470b8efe1c2a334c6410cd124961c897c892471744a14491fadba3c9a48ed4d7118d246e6ab8db086cb04ec1b249198f3a4c0248bc5c32ed9245627595a88317062cbdd490f892a5d62485c78b2721241e054974c920b4bfc6cf4901a5fe389247ed2ff1cf923e697f8ebc91ef4bfc75d48f5a5fe3932473d2ff1cbd238e97f8dc891b34bfc75f48d7a5fe3ae246ad2ff1d29234e00982d306ea4f72132c77d29fd05de1328176919f0ef455948c78c4a4b9a45dc34b26dd198631f866091570d2c9de48a98ac222ea030c68f00c1229e2b490aa91170a8489f4887867a4b3a405c23f2c011bae1ba826704d2410c85789d88833106400c85ab0a2a103c6f685810f6a0dfcb02960d0ac24e9a1ccc73104ce09ac8b1873110d20dd4136826b016e2f5c52b863b110e202c41e86eb14120e648aa82a913f51bae3da837f0efe1baa443c7b506fe0dd416782a9073627ea43dc73104ce09a443d8887021e0e7e1cf90ad218e0a5c78c488784ce09ac442d34921a121ee398826710f309ac8b148758742268a434c3a70f6b1ed43984867892a539a410cfbd05763e82408c491017e18e49f147eb84aa16423f4c791264d1f9e4f681b312c51f860e094328fbb09240b281fc8dd709b413483c50782550c11f898d0dd6252a3e6c23929591ed6133826b2d950f3e10c83ce8f631854251479f92be02ec48647318b6a168c2d885ab2cb11cb6bab872c8ddb245403f89428dd70cec9d889e486eb26fc134826b1efa0dd2308c933276225f2251c26704d2505a1bac375137e1bb4375879f09450dd64df87b106ea1bc439887b50912) (ReplayFast.packedGroup 6 0xe3c1c68b8492f704444bd4a279d5a0e341c78b48944b123c666497b808e1a344bd806e9447039408680672c464e6c4b681c30a6122d62e195b72eee22d2510c02d1aa9287e1c98cd29437141c2054a1584ae046a509c0570bc65702508c251023528369718a09834a06b41184a0798d22bac1a58c74940b24dc0664a0391f60342500c9650ce501d61dc824b018e03140878109126601d44ffc96b046104ce09980268e571c94395919093c71c5c4f149fd876e0be44fdc937004d27e6aea8a8293ef472c8d9843b1fb127d6b6b91bc93e743447e882c7230d27c610e822f023527beb9297210c2d23a63ad876b0ced04164748ca7020927b686691a693d743548a882bf239527a62e68e5c93cf55c48bf49e5856a5d5415a966f0b4a5cd430949d1a592200c17442bd93a2279480182bd22bd279615f82cb1f85278e31384288a7314e411349e1afae18542f59472854b0a941e349dd8e2e150a4edc51d0c2d27661db83d30ee927567da97071f8d27467d290f7058a42f244bc11b1bc605044a5454b8aca152c5be481f838e1c360e180268d0b4d648f1967e8343011c0d081a7126e274406581eb10e919f6484955a8cbb19d4a0295a10231161e24c92ca8a8b086ca4a45318772061c11842d78c820b5a20fc2712d590f662f69352875f05640b388d286eb0944072823086c35e1cb61417797e229cc5f797872fdd052620f871b0a8a11f20a2c2f3072e0dd202dc70d0476161c44b888311d60f640da853111324cc4414889b10460ebc3c1865d0cfa0d841af8685013605240a281772b024b5c43b805b103e55d417749d38ba618524e8c011126e011c4a280ca900b15ac40249cf91a60baa037c06f00d608c24e6c223267a4a4c327847a93970a84769484da0fe485490f8f5d138e1f0c42689cb2426137472c49cb938e1ef43fb891726ce43a24e3c0590546271a4e4c03303b24b6a4e3c19b005a020a4e2c36d0461270e9d889c19d8a131a4dcc5cb27e9228627088a126d20302423c0c1108e1ea49bd8597273d26de9f497ff0c0d26c60f5823092fb044c085818727ae08c43b3895312fa253405881cc935b02c411849a38ffe4bec62447ff8c721ffa4cfc4250846189c2a0468d822204ba345c6c3085a1a2c346866d0cde1dd2216d6e90d8501c62168070933710b4a8046f9885a1be22f8c42d0be112ae21684aa8a5f10b42974995885a513a4c5c42d2ff9260621697f892ff10b4878497d885a31424b2c42d20d1257e216966c92b710b4be74955885a5e724a9c42d2971250621696be927b10b44b24937885a59ca349c42d0d2524be2169744925710b4b404921885a4a02488c42d285d24362169764921310b46b44903885a36d205cc42d0171180621686008d2b10b434a48fb885a5542097c42d025d04e6216813890f710b44a04875885a5032388c42d0e2121ae2169396905f10b449b46f3885a1bca40ac42d26211dd62168774846310b411848058ef258623f7c42d0d26421a3f3c42d00e210323e6c4ed2b3504ae09586c28f73019ca3447b384f621aa3cfc5a70b3e184a2f3c5e70fe51dc63fb87a92b6d1d7e01794ca8e9700bc59d47318d020c946ec92c51d411a1e09486868e5b172c6a1470f8f66017a385c01d056d10b62168e3289f313e42144707a1363412376c03b0fdd1a9e01a957a8c0717347b443b187622e122d8c349193d0d661ac8d148aff05bcc01457b807e03342bcc015012110b6216857b0afe180c210442d8b6215e42bf849d085916c6353857f0af616c42108e208d4f15fc2bd85b1084210e421986ed0d4e501474646ed8ee21d7c33946ad801657822d8c75f0c061a9c2d886ad1d6610cc74646ad889610e473c442d885a111421c8ea6885b3acc2168ec08b6316742d885ad280a25ba353c6a71afe10ec75946a788a210e46bc46038b3a15ec2bf933f08464b7c3018e8d08a235d2301c44b089a35fa2e7c4c90d1e1c3c39f448987da0fac00592ee88bf158459343dd853e0a747b843cf9ab61cc21d8d69116d90dd62e79663066a1d641e743598912122c68f42638e9e582414541238ac21ee2046c6b90d5a16e2015d72111e5001e34085c50e4e187c35388c5100a20640034021ab1a0a8c091401f8336565200cc4e3283d004613186ed00561ed4133801f04d209ac008802100320e5c1d0895f01921e7c1ac94cc8033008401580bf0032008413186ed0f6a099c00f826904d60044046839b01923e841accfb50522117a046c37504d227b449e887b2f5e274a00cc0210dda00ac00c8011032a01fc046872c8043098c01580210f6a26e44cf89b107360e5c4aa89a3017a2492131c6ed06ea00ac133801f04d209ac0088263039e03241d883dd00ee01fc494827b06b10f7613583750dda00ac131801f0022073c06483b10f6a00841a983a9003209a41ee827b1e4a02343999117068626da1eec26b06ea1bb40158263003e00440e780c907620064133826912520654046968c84c71bb41ba826704d209ac13183dd0552443c85c829122890f7643a895484c71bb401583dd06ea03641218263016e03ec3e487cb107a1d2c385882e87bb0dd4133826b00ee01fc1ee827b05264fe449443dd84ce09a41acd4992159098e3768375003209a4135801104c6443c79282a9011a0654bd7892884c71bb41ba801904ce)) (q (ReplayFast.packedGroup 6 0x452c8ce4123adce2f6c5fa812317dd103608880c5018e07bc6288ca71262505c4c142c7ad96149c6ef819318a207bc72583a8831b5c840b8818d093219ec682877301fa042408883690936196c4bd840d058e2bb696089850a611036084811115da14c465e418d815209ac084811109325d840c682b50016169420642c78212044407a8b7d19b623ec50f90c9231a3cf415082c699b7206c2ce9399104206da5bec0a904d624c406396e7143e2df4864918d05423cf265ec0a904d62bb46288931018e5b9c65e8b7c92f734143b980fd28ae2e340b883690936126466d969b18a22bb44bd97610bf20ce473c497b81ea25ecb1d8a1f2192463479e888b230925ee0548109103637042ce85ad12f60c849c586c299b703d447990c722fe3cec8be888b059245cc8b78aed19b6149a682c17106d2126c3378d052896530cb658e7d073a0e6caad94691d5a3a54725c1cb1c953ab62938ddf03261b7419c4ea79bfe38ec15f8db09cfb39f4b6584a31d2a088405381ef2ab635aa74ac109022214c4b7385e48dbf17ac36f4e7dad96149c6ef81932f360ee40888c5103de576c1d492f7193d377e47985e49a0b5d54084959d1b8a206c9e793b512f617449e5417186d2126c24c8171171a03f4b908e5522c6247413590eb1a0a521c05680e31ad709446b593ba9a0b458c72a83a906c619ec68285f91cf9341629490e126e124768758d051d4a03946ef4171a2c60da4baa8f892e4219bc1b48d0522c6395448e836b120618542e88363093614a474a91631caa0d8c9e782af22c609ac4f3831f11e605c40af8283004d3a56baa916306d243ac15a801528d239f64f3833111e52476baa849922c619ec1599749276a174c9b843698932042c08983691bde010c07e80d30b3a24744b68e270086034c087859d26ce099c73e81c7167539f608787af1cfa25341d48e8da6fa463c228918a9cfb4fec59dc42526e125b605882b7056a070c326896c923b1dcc43a93bf04610da60878e5522c624741db8369072e044c085823109363a3248ec10f22c6042c0898e551cfa5c843b9826b093603f41d48e8d046224744af894d1462559459d4e8d93ce0694b4d88f29cfb5d5470082b3056e0eecba493fb1fb608c2501c959104106360549591031a280a73cc2b305621694a5048219042334c1c48caa9ceb1e3c39e4821871e0e0465d42c7a192463479e91850b8600bc45942c1aa92208416382c12171397e34c831a9cab0b348648fc90596463a726cd0b192e5aa45bf4e4b93d61206ab384808cbb19742c386770c8e38fe91792269c6745148bf82c51f8d1806266860088b713d48cf916709fe116c8cb4b178b923cb2492cb1f16122ae44928b169bbf092c6ef4a71869a0d145384e2d95b20cd2712cad929093886b3483a892ab17ac2f78955120e4d52700c0b1236937c61dd82e905ca5d3c4b2437d925e0df26efc39b12bd376610e822b035d375605882b69b9337bc1888db78a8a521a6dac6f713b136b64988c509ab7092c0f780c7121228ca197c3bb28964f3c3268907015217bc156955b007e0a346ad866f0eea24341979755236a31426add3012c8a1d6c3c78d5a9b3f041c5044d958c16276441783a89aff4e04a7e4d2b8f061de46954d79815611f26bac1a31a6535ae0b3895682ab066c0aa4d698776509432b890712c9356e19a881d85e60ea240ac3b70eea1c6640a871888b7116c40e95809aaf0bd44a54a37926228da568c107021a00fc4a680c515a1297652e895e93670694504836912bd0cae0c9832b136614826a4d3e10e021b5c1474d438272132a0bcc0c502f1347e3148d1e9a7b568c2794d378e3e4dca69ac78f0ce534ce49b80d0932b07bc49b8d311329349e97081d09a4b3e5cb128ff89a3f0dac1594d158d264e3a4bcc79512f103f63c780fc9a0b0874117811499b7141c6284cc380e2103a653c06f050d327e62889370399323612581fa98cf138cacd48f18d9623c2628c111021208c216ecea507360b725e6c5c325a10ebe10d83af25812e5e035828c946300545184b8b818e28ca5becbdb17ea5fdc5f74b5d97b643d45f74b3b91f62f8c9b84b298dba149a590c33d17992a9e435828c8e331c642dc4a31801628c217ec93105f90f2e1e5852894b7323452d8cda86fb1a4c279430186020df438f84c2954b2a942438aa6961701247804b0782724e3a576c36903de0ea2098c13115da137426f91ec95db479c2709206826304c483584db20dd2b6636d86d90b712b46498823095670adc2d683029557189c3ba4a938f2e1642541c5ad0dbd29761b48230947737142ce93408df34d1402685d50f6a4ed49e485ef0df21e5436b890d14760c744ec86290e2e1a643904a5b868a2c2a52cc21b04520ebc0d74a3b8f6a24d451d46518ca2250c17d82b694af256c18e4a55843a08bc08e4a5398ce0cf457647738ec21dcc339418d831a363a426c84d23b9294606180bf14d1293e05d8b6c949b068c0d48230949719ec7fa4a4994761d8c1e14a478e2a28ea522c0a90afa0ac2521c6d70e0129063da82230436259c0fc49598f6a1e3c4ac8672947f1b9c812484d909a488251dc6b714731e3439e4a37838608c251ac58f10e928ce146896b126608c2518c01712d928bebaa82b6945b088c10d81fc94571d8c3ac8700943f28a450f8b6c9453) (q (ReplayFast.packedGroup 6 0xf027becc33068e2b727b4c16702b2009a264c1390991070e0e1894e9ec314c4059894e984f5bdc61e833b184d207e1db881e9eb74d2c7a84f558a4e1b74afd4ae39eaa30f41a38ae29eab0d241a68ada82f730cc610817b15b919764b5865c9e6f2e84561833d173900965d68ba1173e1df40124f2d929a282235ecc332d66311a357c6bd0d5d34de59784c71a6d3cae13c828910d70eac4354f279fea3d849fd96788d5f1abc49d4f19986643d46234f0586ae30ca780cc4d15ba30cc5a6964b18853bb662f8adf18ba314cb2e8b5082ff30e461e8adb187e05fc61b4c598ab631621b1c36316120d2458e4cad8b7e27925b7ccad070e2dba64fc1112bb6327a51bc03f2c4628dc01341c980ce51c4a85908b0b4e21ac29881c9038a009c0e1872093c70a2c00a89e29dcf3ae45fa4ee589ea3c1240fc093103e282276cc1c50a7d2d062a4856316813ae62b08eb89d932fd41c78bda86e30dc409d8302839307240e38720902f0714bba40df81be205a4c3c92d130d225eb2088969d8359c43f381ef0229324e5f2834119253afe5678bdf067a2f225e2cbdd067a2f1275ec2f329093aee603855716853ae62b68b429d670114bbf4eada252437c14a91e89d2b0a6414f90b09d1b0a448a048ab82fa22aa5c8c64d220122ce045940b1166282207ed0d1223e0a448bb402b805603f433a45478a8e2e4273ed15921ba0afc8ee47b18f6242d26efc2671ad535fea3790ac94270afc1658fc48853170c017842893cb0a6c50948b38112253432ec81f075118063ad96370ec24c7c8459471030e14c43b385a52fd516be2cd85a70d8510a615088b2865f02cc0e28428803f00b400f40fd865e1e5407e802b0cb9116e79a8262865f03f4a02832e86c70d341a38cd0865f03f49a1832f06c6436215dd15d05764772197c45b065e512c2f780fd0056098a22dc45b06c60cbc07e934301ea25ec2d7912488b70cbca2580fd2686116c3dc96d288b703f419793432da6116ca0580fd00560cbc9a18ea72d960434b118d7f10e9116e07e803f065e4d0c01585e51bbe5b9c33b876b263d0d8e07e9343065e0d8c220897a86c70cbc07e934300562212197d75501fa371440d836300564c043c7891901fa02a432693cf0bde279479a8a1f065e463a1b1c0fd2eaa371440d93cf276a17442e98e7d00564c043c78919015219342f789e51e6a287c07293eb1c720d4cbb1959d1d1a0744220918306c6180422d4e8d81fa5d546e293cf005602a46f693b50ba65d5421292269cfb00ac980878f123203f4054864d279e17bc4f28f35143e0cbc8c34e7980d2588a6efc0fd26863a9c015944b0f7200fc251875b263e377c5688a2381a202ac91349e5807e288a4e9c629056526ce8f58fdf058a456a463c6290ee906367f091f481fb00ac08c96411bde458c72a80fd0f2a1834b9d867713ca231c12893fa81fb063401581191bde458c4fa89f12c82378c71c80fd2ec64f3c142828306ea149c4e993fb136649f41f4949f0a8126ce7f595f9293e03e47f3418d805604646f791630b524f3c07ec1192eaa0ad4b078a1127f500ae01580fd031a0f4a48ecbdb2d662fba1e9c9271a090e665ed835717dd063601580fd0dae0ee43369725031a0f4c9a196cb1cfa031406381ef18a224cc1cc898287a7458c1638def21d61eba0c6c0fd00565c943ca866d121a183430586d7077209ac31483d30b72206c1599749056e1a54141800d27ae034c0498e55123a365207ec9b3005603f413393431a0903f64d981110056405c0878795093611fc0c693ef0ce603f4b1a900b24f6505c5ed8bef136a2fd20c6c9b3022200ac80b849b08fe19b473c96cb1d4e1bdc73e85e50736410c6da8399031939f630687952d7a365273cc02b136619b46e4c6f70f2a09ac576d59d13b22594314881a938b2bb479b49b3936627141338d05005536d65ed8bef134e2f42682c795002634124e2c9b3138a0b1c6e49721208638ca4e2c9b327924f3c336826700561e546da89c49c97175c9554dad9f5a0b1486149b39366458a66dcc0d2d662f9250dc071143608c24d9c26b00561e540098e55197a26cc48e8cdb1a0b2e343398647011a1c0266dc7950cda183437b97211b29280635d95a8936732f472a802b0f2a09ac009810b02264e6c9e78d1f13664fecb378a00997b35b471d82cb1b612bb621e928e946732ec68689a719a5280e2cd8ec8938b0acc158859d001a034a39ac3b903262714970436985121cd4143417182d659aa091c563164d00ae24c8171005628cca258aed2e42048c0249457171a4d042cd83691db21674917936714050da61829412824728cca25817115da4d042cd828909321674917802b01fa0124a2b936706d2126c23f81231db2280e50181b696fb5aac699412386fe5b9c9db812295db28cc0158b8d02e20da4b9082c721d61ebc16390eb06224eec4798e32946700ac3b9817104ce2bb49a08049022204240548a3b0b36167415b80d127de4f3c0df928314652bb624c867b02e24d9c9b847af860a0cd2206c8f323c100ae0b883690baa5d549a29343276a185400690eb279e17ac15a82c71b920c14719833500550b1e3d78e8c831b031406381ef1b5905c60b883690936341407e8773031a512cb90810902220b1c576927b2d96042423f840d2ab60b9ca0b812292f7) (ReplayFast.packedGroup 6 0x51cc13143399e0a311a156c07504a20ab419c860b07a61934336874e87a7072403a833907a6512c0728dc9290d0f4e19c860b0c1a0ab4134827907561e540e48075114a1bdc3ba93bb19ba09442a9946913c601bc4c2937086730ab41348d0485bb1934805404da6864d14875804d2775072603a82510112022c0e4878f05ba0ce4134951d17221ee4ba3944b01ca14c433b896d12fa5d5219cc02b055a0ce41da83d28673072414082dd00ea02241569755094656846f781c90f1e022c0158677021e042c504881723c23c4414889d5224a113c88d42dd83921e3c16e8b910ce5072603a808b0112094419c849b03921ee4baa9747289603944b6853083930ce4a8e826900ea022c044845b030e0724a2580e506ea02c43b3881f129a073409d8b8d0669072603a845b04a2022c19c951d093237b413494710b361694257810f021655bc0e4860126e112be22d833904d251c42d280750b3638940c382510112022ca8e84af0a62284409d89fa895f51c436d826901c2252222dc33900ea069422d449b86722e44a8e8075011602243ca849b0c161ee4ba388a528960dd4486862912d9126e3ca867289335fd42fc445baa3a01d40458089051a0a1c2d2944b12da0dd219cc2ad00565c8419c83d38772309c7064339ae424f3c015826300ea06940d582ad05ba128c6f789e1066e1744474810b11660c8216ec2ad00ea022c044802b2e4219d486b810f0216099c9b380d30ee62e342ce9473184e478440b8a08855b01d439997d7279e00ac131cc21182e5ebc61942158166108a0bfcc23186e5ebc60c407582fe0a0403a417b801601bc9728742810f01bc1454075842a126c03a817f0f1e05ec1dc80870a4e1b740c9877501721c4c64f8c6d2ebd021e0bd8075010e085424c849b21d6098c15682dd26e1098e69a817e810f05fc1408263021e021c0bf426382fe0a0410a849900ea05fc9fd8d352b4222fa10ac17f0f1e08520bfcbd72e4205fc23f802b184905feb908263023201d4015817f0c920ce422d8c4b189a311c619837b16990ce6131817f005619d408c93430c962b7a131cbd700ea4fec0bd817f0ed64eac325864704c6043c212852726e2064cafd426382fe192c32382630cea568471f426382fe01dc325802b0cea56849ff8f2682ff0f4c0bf866f29860f4c03a817f2eaa126c0bd83b904c604249a18339276a1744257944b0506206c34693ca895f0f4c03a817f02f6126c131934306724ed42e883b928d2002c0c7867d130a4b9419043399d8a149a131c3d300ea05fcbaa849b0932161c0bd90eb05ba098cba5937085bb5edc7aa4263805601d40bf847f0936161c87583d3093205ec1318b2906720b72156d755084a108400a93851ce1098ebaa9469002a2cea0bfc8ed07a601d40ce8587023250149a18ad7279e3cd49da82ad0ba2011c257802b00ea2b8c0bf826309e6527c2404ad787a623a42c381192c8a05ec1dc94fd0cfa51a419b4927818a031c013458787a601d4ad085870932043c9fd88bfaeaa2cea2c3d3fb07a656840bd83b90b0e00fc086962301a22b5c43a933d244d161e1e980752eaa4fecad085871bda10947fa458780ea378c71c83d32eaa4fecbc88feb24fa109c27f854087a700acb93867508fe5e9c61242dd989a30cc7c48e7884c7311c8508c3282ff098c0bf8c591dd9098e0bf90a11dd901d61e9860b0c1a05ec36b87950b0e098c336890d117e01d4134881505ba512c314881b056e0034955937085bb05ec1e982630cda311403a82dd0f2a161c305860d121a22fc1dc94690016063c9a292ab26e231444c286fd06410b763ca860b0dae18341348815121a5c941dc8d95124e0a2ca25862910360b72493c24b04d20ee400a80e3031e356c08a4075988a098c3ca817b07a6161c306860b0cda126c23f97250dae00ac49387b5102a0cdc76290eb1b1e01d47be967f1e31249e3ca866d0c161834b9286d70772249c6ca833704963b0403a90ea988b00ac0bd826309360f4c3ca860b0c1a19b4b27890d0e2e11fcb928c449cf33df478c42638f2a0f4c30593011cf20464131817b1cf2591413f4e7982f61e5433b93010dae4fecb279101066e5c244b143d387a605ea612cfa518652b7e9ff827682f705ec0159721186509ee0c8817882f709ec0bd878f0056221c8bb92cb17ae4ffa557d81d22e109ee24d847f0056221c1ab8c4682f700ac56f817b08fe126c612417b84f600ac4438adf077a5d8c3cd86790cea2abc03b8f0b02f52abe08c93432d9109ee13d802b110e3ef46cd427b955e2b7c0158f9f04f52abe56f802b110e2abc23f849b077a3c2c78c4c25877a3eea557cadf0056221c1de8aaf0a2e3c02557cc250cea00ac44386f70c1a591c8bb8adf077a2aecb64964f155e38343068795077a00ac8b796431b2930963ca973b0cf12b7e5eb8ade9837166c2ce80e9275a23ec15b4adf84962b5c01593ff077a3e9256bd7ed1bda39e42a94887868e0cec56b427b80562b7c62e8c25110e09e413d93cf183502761c1809c9ceb1c5473a4fbd8ac231327ddcf7d188e2d342b195fe9f6b0d1c1ab4fb386ae3172622cf7d188e31142a495fe9f4b3df4623845f18992abe55783471f3e4c5c41f889f189a4e0c5a64f9fabd6317a7c4c38518552abe5728391155d3c2e626839116990f0636487851e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e3da81f700452aae6bf91248e6f1cdc4814a7b83ea07bc1184a11877204dca92496d80764fca09bc13712d927de1dc88f31c1925a63b787610e01258e0e08c8c8f432e8c6258605189118ae21884208c470e44b5946118862109a2eec5dd1f9618448cc45dd8bba112c2268fd88bbb472c2278fd48b0f1e343804113a14e044c60c44318c462aaa1f4d78f091e123453d409398aa2a1200dc0950036011475984312afa53ec27184ed2c9e4fec91593672ade024c8458587129616742cf8065084e1094add83e9033a09fc1b243e99bc60fa2218c09500363accad084312aca55bca7d93fb26ce01942ce859f0bae4adc2c38427084a56ecb4e819d0bba0d922c3d75113ee114421c8fce8863025400d80451d66378c19594fb2c9e4fec915956f09c6252c2ce899f084e0fa6a99847a87c32b6c4d4432b87c20fa41958fd887d311242178fce87c33f448d5843d23790cae21891b285bf158c5c24113a14e357c26e927280370254221811305be405c7fe801b0086024c8458065004b09fc821401ba7f6110c69a801b1b2a3ff404a811305be405c5ff80250dfa1bfc60f86f7084a109c24b846b261a32ec15887b922c6221c4b18ec5121a0104a608520804b34d400d8ffd012a110c08982df202e2ffc5b9832b0b4a188c313862b28a2458ca38888715c2435c0cc86d728260bcc4868bb30f2e18d4012432ba7f6365404a8113202e48acb278425084e25a424b846b07860f84a8e832b0df61aec9868521131632ecafc950a87c325a49f883e1135216e48b19657110d0cae80b809500ce4e2419582e727962f8a195c81d065607046a942df88862ffc1f48d351ffa006c021809300d20254089922b27f63914069859d084a109c24b949f0b0e149cbf882de87d30254221811308fe4fec69a8ffd0036365450885290a4e1e846a683e911e52846a0a969d25a619ec8b147a1a7f6365404a811308fe48ac5ff858707d30fa4ab1458791e638943d043e997fe185c9fd809500ee0ed4aac94c302d20e5c3ad89a90b0e458c00583e927fa542c86b43e98a4e3b1450883e88f431e844794e2d9346473a712c3b9093a14a42938e7103264f9cbaf96e31aa51e861dc849d0a4e39c43d0846b0dba2aac2134ded9e1630ca6cac4692b9a3ada6b6d21b2026075c84a4aff868e0cec57f4d359a6a53647ec4d35886a34d26add8012a9534d621e8fca9a57325c8cd91d120c2164c8b5467d8cfa1a32691c36d29aa0c0a65dd42517c6430264fc6d71291221e4438f3695c330ec5708347175d325e14c8c95a22a446c81f8593224d307e2d2859d0c25258e9fd908b12c52b6eaa5867a910f221c60f834115b52076190881d063d324e23f817698ab314c2498c549917464482984e1230531669c79378988b26a48b14929a1b6138481748bf925222fc645834116292c465888be8984f2f4c5ee8385180130961c88caa852b44848e4829521a901365988bad176601345cf4c1b92a211ea1b1c3632c51306691e84df24692abe557917685cf5474033950b01ca0b9a5ffc02b01291d163bf874493b31e544ec475f85421d7a3ecc38d0fb1007e26c801e933b120c4ce493d849224f2450c03b1141164e270859292e3491c4b84bd986964b3249cc6f1127124ae4958e0c9237246c7064bd78f0234aa327c23b27050526327814886eb0eec1ba4bcf830e5aaa5e2c7912d992d1e01e8b4686e31a641b846f18de20042435c27910d516de3c085b6972300ac9a341e9805607a259dc38d2be123962b188e4929358dc4a4454d8a9a159c5ca4b35aaae15345c44b29a2360a4486545b18b62322c1a18cd684c75b9c2f2826317452c865fd8c0107a22cf2588cc6f198e5ebc64a4365863e0d941904579801a15e257bc44b23712b8e716826906612b7e42283e68887110c7ec943b1fa1110e2219195089e46f2221c449088646724f1c9e322ed2b5e00a828a94b72ffc5ee834b1599284629397bf1ce1177629385291eaa35342ee4963ac6e258a501cd1313f72c7c1a58cd293c745fc22091708c37186c52d433d992e2c6419e8ccc93ab2ffcb808bdc92db04ec118492b87560a5c6a24929978a2b3248dc3ab052236c2476ce3b089e35b245fc34706762bda459cb3917ea0e445ed47738f2a1c0236dcf51089e3d5a2c3d3fb2456024c293887505be527c0e645538b0e154a346cc93162119f65908ad48c0339346664587979e0e441c18bd88aa72d2459a8b368a9b15a42b68d22895f16b431486df0ee9128e1c18cba8937158424d4437886e3bc421a8ef8886f113c21b8f72827304e44c0449b8efa506cb08445b989630cc19f8c2087a708ac2844265a70a3faca3e405b8a9a016a0e4c2f712750676089810b046101d617b980c80271e54009404d87160992015c02b174601d412881c907a6013448d819d0bde116c96082ad130a3b7a156c8a504a201bc1ba828a833b072403a83d3009a246cb9082ad04a2154c0ca802b2d92309c1918929030e0cdc9608ec50eb61d8c3b5892b033a59ec28f815b01c224dca43445b87a60ab40e4807504a25d1c427800b002a038ca25948701a2306c9da43d3839201d412883d32ca6116c5c6818725820c2c19a445b839201d41288499289619340729487268236cc024845a89330a24501828688b7306c06843d380ea00ac9e79721171a) (ReplayFast.packedGroup 6 0x4b02131c2630baa01d45d28c57a816315a5d2cfe32686098a56ccad928e5098e03a826302c62e92131c2630885315e4f096e684c701d42a292c92eaa371403a940b0a8a4b24474947304c5308e6118c57067e30da4d6c931272902b605689ac975324dca404b018dce16fc00f44098812102c2d295f482ef1444205407582ee330c03a802b00225054682836295ff3b245d14a1f943e37b2528ca512fbd01d60bb879b005600445808ba90c161834ab58517198601d424a866d20860ee4c06890d0d2a1c5caa289610c524dc49a18aff073e5b2c4bd89eb17d20c1c22596ea80eb05dc5d4860d16021e6c01580110cee24ec03a8342998745c48bf844b22f5262e280898a990b03643ec4ba9975205dc58084950bba5d549178363303d2eae36092f8975305dca838ba58056033c2214b01a82a05da0cfcb9d17662e7c5d38bab033e2ea2578c795159300ac126d6170ce505de126817714af00ac0088d04949f13349c7906c94673c6431d8a328e43293c54846dba96e483439492048c9f193c1a383411909193e580833b15e1164e1b7872084672eb41ab8ba082ef09340bb827f04520ee4305821904423b1466187950dae6034306802b00220bdc4b0893b08623bb433b417782ee093401580110466164c23f866d0dee25944ec864f174a295c1bf8df1110e274c8b193752f5a1b6c6af8ebf03365acc5644ba58c9e093401580110b2619b44b286f713b208cc52b8df113a638cc79b4a57849a00ac00885930cda259437b89d90dfa1e5452b464f849a164c119864e96eb46448c787252315278e2188f788c9f183401580110cda182c37b882f13b2259437e87951b924d0c52b83a903ee0c7c79b90552b46179427988be8b2708cc1a1d04313c508ce126879500565f14995973123b20dfc1cb823304361bdc37e92c9174a19b43ba870313a60d0c72f97ad060a2dd469a84ad0c9e3df47a68f390b263c0a69ac47f26ea34d46af819b159e51b456a4b75805638cc5ba434380564d0c1cf83430c9d2e9612687952656086c96497c5072e4764b98802b0cee4b2ca488ba52a7e48b272fc02b073e458c3274ba5816e4d0c1cf8ba514ea221252bce5f268a5eb40078a569cbf397c73d437d8a1a0df4a8d4e79889e3d8a6bcc0a51af10d0e6e09162849b09341a183630a4e5f147628bc3282e0c4418283131a55357e831904b058a3e3a1a1c24d00560d8c73c97550a4e5f141cb8ec51abe2f0c159839f06864d0c9ba46db858e0c141898d34849b093436d8675276e11fc1cc46db8db63ff25bac4ad1e75231eace88c710351b6e126802b2eaa4d0cb648ba30bca3714a8a8a75073109363ce932b04364b24126802b019e2dd401584ad0db63baa5bace331352607a467c8cf16b22adc1a28b7494e302bc213434394e201fc1a193a894e32a845388a62974b2eb45378ba5166254f45d94c118c763be2299cba718022f745fd8a770a662fda53ecc0517ca3044aaf8a7c9cfb47c49048f57116a438a24dcba12d662eb2164c63b0e12126a15dc2bb059239f2591c9370195296e52d8b23162a0d3466b46938d26130a497c92f2f1939ee18d8e7b06413df679f829722353dce32689709eb3002c2074f51999a3d161a48d0a94f3174cbc1406d80da5e6253aca752fc229e279bc4ad110e3cea55ac017156939e673c8ba295ff3df45d1468d9f222eba014cee900523d1233ec68d15fe19f2535c0c3017e29aa1b5c36b2e92347a79ac43323653c9e18292e08e4318a43904f1190d6021a55fcabf1fc9045e12c81169e0b05bc19045f58bf217d2780c0db29b91bce7c1891c811b09ac379808c893f00ac24f4eed88fa127a766ccb919a2269c6854ec1a84e51a275bc3071ca912be25782b29d67195c86080f12e1d193e5d68a6f16622ecc5cf94890c9d39e656e834d1895393623d8e3f81de51a271dd0d11e860a748bb4e2d95b20cda2facec50812363c2fa833694cb030c05f8a6485d7195c1754e2594e6123c5f74d31881e00546984bc397862b2a64cc341069a32626e0c02b019d0bae07882ea9a6300ac698840e97872f0c1a28bf295eb2a7405d8b7e86870d0c57a4d95872e5f126bfc5ef2fb1357e76292c92f2a23ca6a6caf506862c7255ac015039a01ba558cab51cde2ac26a1c39702d2564269ad375052e3252670d413109d0b2616182c9217532c62e085c724111bce31286290de50aee15d90e2991b04dc1814c5586da0732354d3cb10351a8e35485950d45239632088e498333d64b7d90e4971301bca344b738c825ad25b3cf530e4a3d5a386c0e52c1d0dde31c8ecc855f0ddc1bc82af0e192b6e6a184f291f7154c5b38adb0c0a23ea2a3c3ad0aba151a47dc8fb19620e2c6704b6999a218146674ae197ea2f6c1c28bd090eb21d42074adb8aa62d9c3028b68952740d481848a7914e2e220e2c1c5042928f62e69276890f121c51e48fb96d22dd243ad3650be10b3e06182ce8037006c1dc8177876a410c706401b90ea4d9c00d8095021e043447d88751526588c03495a100ca00ac07a803f21165c9413f90d72afa25d4515817722ee46f48df972323721c9433e4875812a006cb11810d10ea01a4087955b139a489a47dc09500360434b11887500ca01a4083810f007e422c9fd802b01a24b9447d89cd1b82489c9b38c612d961d0c30b87a11c59)) (q (ReplayFast.packedGroup 6 0x2e8a79cc10b2ade168c2cd808b01120944015850f0a32069440f8f392b56127407c8f7d1f813d3617a89a49e730694add876698ab0ee4298813718a937ae79c8deb1e720944785802b0a32146c30b96451b9a00ac23f93992ca6166c9a98fa50eba530c3794f3984a243ac785c4ed035d3bbe49689769a23170c2df85bd221931560588c5496872e042b68d10906b2d0c5dd8bdf106a302a6d6cdad06ae2da275ad6770229324e64986f29b5b342c3028d08947b18d45fa4a13a01a36b4509900c91f71904a1846c784e65b6451e44bf876e384447d8e3486eb08c409b8300838f56940e34295852a0b9ea85939b05ce0dd42d28dd4838f09b43638251097e49e44a741c3838e070a41ac641106936d611c899c8b67162c7b5889b178e23442d948a1a33a474c8b688a120c510fe21f919c9a6b3ccc79e8f4d000e3ce2691cf651ebe10f47774d19871e52b2497c0cf008e24ba4cfc99f0a7d323e26d84cf238d29dea138b9705c916662cc8a7698d7408477a82a11f55297e52f8ab6989f15c42ba85771a31306e8dd90d1053e45da5ebc76b25852cd6435828e957b090c55e80fa8a9b2cd4aab854c9717470426a91cc95f353248be4aa59b6a34d23bdc7810ef62e6a544caf9191d020e0578c1a800b1f040028082946f15242b08d1c8ca309ac32843018162348a161c4c70601001e1618006945316045eb46258efe5cfa009c5ab00250b8631282e0826709b40994a1d802200ac50e4991802200ac4c846f99d6a1be24fec24b171516d61db8a3685fb16d417e497d92fa5f5a4d2c2511ec11946328966e916b09b44fe468b854222d2304c5d10d15154605589a48a8f28a47854301827a0c0210fc21f0a8e15421acc60906b22a92543cf672305294e5298c6a89172a24ab68a870916313a49cc4e712712d9605d8fc687030e045b2435989260d626b6c96b03fd06060c08d6c9f9f4aa4a5a4a85817a2a125c3c783170d0b86170960e8db3169c36c941291a7234c7e5c94325853f2612296128ca7200423b8653081d3d8e28b83ea9d73019c1ef44798f6e430475c41dd88f2181c7b1418183ba06027e2d1c120be13648e64fc3a3923d1c86a94c923453f06ad6847c9f7f003ca26432f844611ec1974fbd99ee181467c4e7d8a4e527c73e4ab5956a0a2a7ddd71701da03c42054fb196da155c66541dd83b607747ca4fa5821255827cfd7e51b013e4627091949f1308ec2c5448da50e12442468a9c85c70b8c3034f81a32e467c26891989efb509407c90c0994b5a6426996c6970f16dc2c548a7994a1234b72454f970e153c4534f6789aa46227b1c47708ea03bcb78493989fe131a171d4250bf224e4b6782e29e9f5c0c7e5843f1fa107e6111821b03f13cde86891bb05423d0a776c8d32585309686a91c905423d1a251c94b290d0ec61d884a3184a0d4c1c583b09dd7333c688839117013ae63038287201601ac23e4cdb9d72336a5ebcbd70efa1e1c697499981d62662764c13712b53aee5a08eba9d7f1d6ca3a4e7dac1614fa73dd30f16c136d69378db49cbf15a42b38b489b6b48cc268923c8947128c6694d35a4e648d426a926a914f2e1c4534b95962a2fa403f8a968b9f44bc2e74b8f8c0a4c8a2a7c54f0ad22e3a2a8cb950aa22e3a2dbc6050b6d3486005977a962312341ab4a7d97f60d5c5ee4a4fa1e63d9c1499132946702f407f441f883e568a49ec283030e24f49ca49598c4e48ba497c1f114091c2e7c08f6508a23bba1b7d3c3213e135484141898c520dbc385895a80eb062403a8a568d37003c00e8f4f01a501d60c486fd00ea146c28a87952fae24bc336940b0d365eb49a285451bb2003c9648d1526f22c4234dc075125e502c336847f0d36062437e86f70a3a146c28a860d0c161e54beb802b00220e7c4ac880f0e7a20bc1bf8cbd0935256637b802b00222764306860b12b22594476c8ed1c25256638b819f22c639546f889d2925f110c34dc1890dee01d428e802b00224d0c34d847f0cda502c1cf89d90ddb36d45d1469b83124d0c03a851d0f2a00ac1cf867725964c045d18a752c6a22121d0cba30c762fd20c4c92f07420e9c0c48958874324bc03a81630d3601d44978249274a4b041d096e68d3700ac03a892f272a092458793a506fe060c6ec854510e6073c0c4845d074234d423f86ed2c7e5ecc5198a5102624de4527869b063d29466218cc7152e33ec7808ce2946701d449793951bb20924587854510e606240e793a506fe00ac22e83a11a6a11fc376963f2f66363c32d869d0626505c73e8a7d0c762e8a376c195099a146451991eb20e232c437649d58b622752497c18900ea348449796e714a134865c6947294a337040158a511f8d23fe12288fe95eb1c84a248af494cb29945d14c9d814a11f219fccd5193a0cfc6904dc9996633d44d38cc69a6b062433a492fa81601d23f3c2311a2a02bc4cf46e98f063ec43c186e88e6f11c43f344af8e6e55aa131d3092b05062669a807528162f3c257845b095e34d403a82630cde19b40b196ab031237241d3837f0456060ca05847f125e146478c492f9a2a24bc8368c42895f01d469a96ab0456098c337866d179e060c0b181891b920e6c4ad8229259212bca0581952dce17948b2905122e20c4c6f6c72d23013726b55816313bd37166e296ca9a6b37042ee4ba584aa) (q (ReplayFast.packedGroup 6 0x5d1c1cf9379174d22a64c682511152011c0d196671a6602a475348a981a21b9423f87330a3a09449dd92c1030a5d1c1cf86f28dcb594c23f80d10e6614743794131ab0602acb3a847c81a3094445480d1023a591407080e31bbd0346454804d04a20344a0a88f12ac50346068898d021222a49a0859f0b3a4d0c1f8936700920134128802b17461e8449581310a26125c583922f16fa2a940c386e48263263445480d1174624ac4f540d1968224ac4c688a926860fc402480b7009a09440688b7d014e02a40c381a3026127ae024804d04a235d4b1f48a996a2558c1bf9359282a2634026802b0c2e594c4f58bb1174e2cc45d78bad17661a8445449eba82a4d64ab1837f016e350c1cb89eb1cbe27c25a8c98d04a22d4452ac11d14aa59142a280471a652d4601586172ca62e8c01586172ca62d06015847f0de6125c5904b2b8056185a590cbdb1f062ce45f38db517e1018682a80612d3123c6188963e8dcb308cc0f4685808e35d2098d59b04de00ac372845b11e2310c34281308dcb41544ea8cf916f6331c20c917d23021b9411c838d05a12b6e02694a2931b09444c6851d0c892636128811501ce038c07090eb0056185c4c68ddf282a594c559cb3917ce3e0c5f88bdb1b6a2e8a2b5c251022a038c07090eb1ad515762b5855f0aba2d5252ec1cb17c50dce1138373118d23c66218c211866312c5a688f11899289e5f78bf507a22ce2508d60325a927c65908bd303662cf22b5cc5f0ad62d42243c377090d253601580f51925121e59c8bf117ce2fbc11d8486925b32bcb2a48ed84f20eac9608b0f12411a6e18887428a7714ec21345b5969e0ab22d5cec52fae147a20ccc430c7233da19ccc4318de32cc67b8e6f19f50ab662996b3186d059622d8338816302c409b836d1565013620c804d02ca0ab43da894d16550ab620c81a50b56041c02682ad2bda29ea2d5c04d02ca0ab412889630b56378c4f8811b2c82354c07084231fe916ae015851b0c2e16ac2d9c26b04ce458c77745ab8832042c02682ad129a23b45044419809a37ac06280c702ca24b2026c251005601342d583b9030e24dc2d980890116041c087851b0c2e106413380270b6a04dc34d833517ae0f324abcba313062ce45f78bdb0ece2d0468b4419809a16cc083808b011216ac0c38251077224dc20c82692bb6009a20cc32304a2065450890d70832253a2d9c16b2df216ae2d5804d0b66558c083808b01121ed428d881f2dce59fc8b748e59a6a3d2a2d9c16b2776591402685ab0f6a05acaad95db1bb2151428d85190a1e0ab412885b300920fc40698957063a167c054830304e22b6a2d9c02b0c2e558c23f965311ca4f9c9928a27121630b43d0845b0b662ec22d5c16b04a216ac0268b5d01160ed452e4b5d8a3614649dd8185161e1514128850f0b560ed402682ad00560e8c0b48bb504ce012418989570156185c65380d30b36167c9a98adb0a861d947d28475114e2d744d18f2f23f52ed612885ab02d2146c28c8b0f076a00ac30b8ca7282e2d760158f0a94bb069469949b3a1ae260a496c02b12ba1b3c49689828b57013415681951366041c28d85ab06260c14b73865da0a245c46f691648b570ab4af6808b01120944015851b1412069430b85ab2736483c86b8a5d2dce17945d145ab8b4e16ac1b286c10cb926ce0268251005615149dd8b0f0a3206144d982670092255c05480ab16ba034c2cd93531f4a4faa5aec765050238824d9c51b0a3215141bf93eb11cb00ac30b847f2ca65b9c5ae463dadfa1bca25fd5ed1a65056e17a83cc809b12fc114804d0f6a038c070815b2776042c1568442897f00ac28d94870c2e06940d5804d0f6a0ab412884bf07721d9c31e8e45063a315441ac2c70f423ad231ec04d097e521c3da81ab055a0c647a69370897f00ac28d94870c2e022c02687b50112207c0d281ab0a320944ab1811b05ce11fc31e8e4501a60c742cf8303026e04ec34d8e110d0a12fa31ec61721ae1bca24dcd3d063909b613683cd86620cd42fb874e84db09b46ab404d9bd6013415681a511da06742214295906a512459b8bb511ca2f82026c519044209440b5850f1dbe013418982250446099c3b3808b055a034c11282230b3e2b6a04cc0991abe26cc3969164838f0a44898404d844209441128223093605a452e802b1dbe146c30b8397079a458c77787670902071c1848c5b052a1a34026449b9dbe0884015837f0a36185c6f1847f0936022c044865d0d82071e0b5850f055a18f40e384f2893709ac496916309353c2e5db8b3917e22fbc47d8ba2938b27147864dad9b5a0e6275aceb51ff6409c22590209d6b3ad491d844d24e13ad6228844f246913e609e84f89bd714644c6c2510c8b00ac75a811889f302cc29b84f8855b0944156864504ce3d84785898d1bd53d863228f398bb655ba322c2ad0c8a0314063816504a250149cc85a329262b441e7959d1d4e2e8a322c251055a37ac045808902ca13ac32289aa9bd705946bb8f0a855b4d9c2768deb034a0ab4083808b011213ac1288645063e207cab78d332bb6167c1dc8302855b00ac6f595a104a255bc9b3859b0b3a3ce408d8de313e2038407280e7055a146415a90d7114e22145d14f399bd6042cab785a30b364d9c01595a1011602242878519103e3ce4ad5849d22c632ec1458f5fa1ae) (ReplayFast.packedGroup 6 0x57e22e7c51102c64adc479981e89cf1e4427384e90b9d17c600d9652842b4cfc10a81fa81ef083c07b81e48b6b1e749f742c185820b6c5a641d3809a074a2d9d4050bfd127e24a92ca893b127c24e45ab8422526a2c9c23f0d920d2caf2456b809a006c08e455d876a0ee4479453bad0619a2264c6c125ed12fe026801a885b174421644a3a54a03fa244c02b2bad121e00a800d0123006c0268090883f270420f4479801e005c04840f380c603ca21bcfa11dd20a847eb43cd8f6e11e44c5850883c308dc05e81e085cf18ec1734115a1d60454072895e86ef0ddc346432f81c6263a193c24b03fd0bf612c80e7092e047217cd7c125550b9e31c8cde857b0af48dd42c3885e433a15ed0d11e86222c8d0426d8912142c3ab42519f6630f20e2c2bd142655a419341c38a062c1a0cec7290e56474a0b0d1cb0e4e47320abc6950b261dd2085cc65187d018621895c2809b042c026806129f657b2030c10b00c201340ab80c707da57b2085c06102c6018408580c5018e05843da8ad112b90586085806103de367c030810b02c20314063802b0d9e2572085c161033a0134aaa844302c2018401586cf033a042c796419d80560584367856a82c301840b0819d020e2b443da81ef141106760b0819d0886058408580610b663cb20cec04d29f505860b0815700c2031c0b197dd02ae018406280c72ca6260c4ae4161809a055ca518061018a031c0b1895d20aa261a0abc0611b6e05840ab804d0bba5e0c2d184a282ff05fc5d3415b8be2103a095c4371a45046e1dc83b52dcd044e8bb91bb0532447a068c0b30a76089a045c8b31239022659c8b830c0a2e02030c02b01a2022404581130a3a018408d80d501c2039464f8733174630cc6248c47182e4c846104099a0da41041488a9280c3044c28e806101a206ac0458089032a00ac08d80e101ca039c0838733025637bc72293672c8e327c2ce863d279a583c163936d060a325c04c412b8226034408d8733034a094408380e701ca1474030808b011200ac095815b183e583c8b1415ba1ae18f2095c0e504da0a1a08dc1130a3a145403080d103560694045808904a21ccc08d812b04ce37bc72293672c8e207c4ba89690b36167440d8a09126e56aca28894f065e1d3c09b894d1a562aba095c06104a2046c06881a5011601340959555097d04ae0958269136504ae068806104a2046c05b811315b657b450481b1034a24dc399851d0116022440f894f12a60b9c86b89568227018406881a50116094401586170226505409587a11dde06744a580e522fa056c22d412b8226144c0688061035606940458089033a041c0959367088504ae072822f282a09445e281c310f204aa0e1c95f07520b02095c94b01ca0384111804d04a20bf417c8897063e0b0c0e1812a833b0344089941500c2069404582512fce34cc1dc81c482633ef45f441138056034430b806103560694026851f026216ac0ce87a111e24d6462183cd21ae39149b38112879b15745d88b31175a2e745d9823b0d964eba098c08b04a209a409880e512965e94a8596a1079904c6a8e826901121d9c243828d0f6e169c2fb81310a11121ea8e8269009a094497086e5026e26944c4419d80c203440d581a5033a099c72293672c8e167c2439563060a0e5c264956306fe4d641da802b0c2e013450a8131016e4de44f88fbd1a5645f2243c0d100c206749b384870993041c221448781a201840ce96470b3e4d9c7228267009a16ac28f802b03560694128811b06ca4de427f8131287e5a2c7068c890c790d9630b89d517d23ef48be419d8056185c86b819d26b20d94073848686cb03440ce956306fe4d641da802b0c2e435c0308a15141202dc0d88a26833b01342d5819d038b5b9c706419d8056185c86b819d01ce18f20e1c59d2c1d067601580d10c2e435c03081a504a2046c50480b70362255a030c0d100c24d9c08785dc82630134128876709910186068810b08fe06ac0d2808b01120134128802b00c2555430b86fd0f3e27bc28a851d02620674134951d103e2c1c9bc85b4833b11fc02697d7033a0edc6c58e131c8213842da419d86ca0672098c02b0f3e185c0878cbd033a0d9437588a880c30344085847f035606940458089009a09440e285150a3a1ccc09881c304d2547440f87670b6a53ec03041c38216435c4bb8ba1174e2cc45d6881f2de504c606881c5021e069465e819d026209a40e182e7115325f48b14131809a0344045810f034a32f40ce8131038a435c43c81a5033a1ccc28e8515021611fc0d5804d04a2070c3b388a900c3153c03048a997f62f744d38bd2838b0344454898d1ebe09a4a8e804d021e53ecb4e81a5011602240e2819c931b0344026810f115253ecb4e9415034a022c044802b197a067459090d704d207160e2937091530344454898d076a5474478498d81a200ac45487a1034a3d7c085804d04d21d9c2a791c891e300ac3d0804d0b56116c8be48a9809a034408781a5011632f40ce81310bb91b96be192e082634abc8b18e550b3a3802068c251131a2954068851d131a0944098826700920fc49a093432c3a25a42cd86e503462df2372c02b277625749a980ab1f4904c6026898d29460424068851d0a2a094401586e50dfa1e7c45488f10346556c24e81312ccd23c602682511bb24eec9608b07030a)))) (q (q (ReplayFast.packedGroup 6 0x16742cf8425271e408422c84f512e210dc4f449718fea1fe43d288b70b2f10042cb92ec91c325c4275902911c225dc271901c92ef1fe445b867f25da40824b8c26f2ae5259e95b8f98800b00e44f49589000a1fea4aec63b21d9255e8d88439239117162e2867f09b2581cbd4474f91521d3a342c3150d0908be2e095b680c308bc030455b8ab628da0c4c759031112ae18a84aa92ab1e4497b449f8f36127a180c045298904ee09d830091d70a342d382690b363f2c14340c9808e0324469c1f1062a26c2123c2470b022aec0268fc88f6b09a44fe473993163452257c739095d05e612581788de31bc44694389862a2ea2164c389059101b62f6806c83131d940c442af8f6a0aba432cac3009a29ba3efc491090a33aa35ac6b52e451196b1d8caa882b036c0da841503c21f7c432888308ca1d444754953815a0ad24a7c64d12aa29da4a6c02b2a7d108665d849c8107109c0418420926b08d411b823914c124be6d6917c925700bc01c8f0e91e323c43c18785199923c6685878b19a1071e0e390ee91cb3da4a93436786ce0c8246ec31f2796568a46dc46909391da602280908ec328c4048473f80ce0242366c03f27250b7e16f856d0ac22dfa16fc2df1a191ace11192930ca50b0610082c08c071ad41be457d8446086c0fd454384022d320cec229066a2e5a0b0d5c903a20cca097c6b300e9001e06797ad000d01be5ba819d02c1001e02380cd02de058c18880072e624d842944007862a0c5c188830b03d607c40b7806f025e566c49b80ab014a15f452285432f0a5d7c2cf81c30b9e06dc613800711ca0a8c9db454380de00541e79340881b112c79a43cf8b360a2a097c1eb02c607c418a8047133501be00881f1062a07ac4b3823102ba05bc0b1830b06220c5c023937f00de04bc0138eed01561d944ba8543079e140c36643cfab36173c52d981e80df01bc7d197b912e1001e8b591cf22a6001c8e841a3862a011c0b181a2877711f424e41a183420c5695b8dbd1c260c541dd83cf1b6200f47208e0b1c5e136cae387f9086622dc70f8603287a1ca470843cf9c5e4adc6de83150ed21d84188873f1c1a56741d583b7077239047058dff1c220c941aa8729190d0eee0ff892a862b0c5c706840d07760f3c0b18315061e0eac1db83b9076a382c708832516662f02206c3bb07560ee41da8e0d003636c471a8d4515e6178c3af43bb8ed21d841dd81ff19ba1bf420686168db71b6c8ef91db0e4a4772466c4ed29f50a6e14d92bb1c1d22e60d58fbf2d4e14a4acc806500c6093c4d843279dbe0c9a454c0e50ad5225e3cd940290ff012c9c945498a921554606447782c6092422e447588ea0b8423b472f9d2a3ab2371c04d0be1198e14685a7191917ee73792ff0c6e1e0432083890e12198c37185fa8cc71c243c0947f1172237433186e70e5d21e617b86d8905f18a49a9882f0e2e055c57146a58cfe1a92433ca9719c6121452848438be217bc1cf41a3809a06a40d18b22903f13844dc47718baa25ca0aac29d02a902161508917033602123b7c617276a01d23b3c5cd005e0a74139408591b602123abc02d0e830a846a0473b9fd256dcadc958d10fe1a0a39bc2911cb91cae02081ab24011bae03386cf807e0242342c1a90d091afe2e182a10ee2385a359cdef0ce902ce0598a0c8d5707d439b8a7a8d1b00fc9818579119a2442334c06f2e8d17de384838b28d5154632085f28a1304e463640fb848603ea206c3b91e5601d2201c02b276a0dce04a807483ff06ac00d41398f2204e4015801103fe5d7c37e86b30d5625ba0ffd75f122a0dcc0ff801b080604e43c88075080f402c427867288071b0409c81ff0a4a219c97085f710865ab20ffd4e70b1e07fc20392c1027200ac0ff857b0805101e09c886703fe539c2c7802b080e1b0428995871bd2085448a840d0af64dc2206c1ff080604e4015891506e61ab4143807486e704e432694e703fe163c3c883a7040207f4a6f822306e6509a203c011001e005caf189aa827307fc09c8403874e08020ddc3eb07da166c7ac41398272101caf694e70272125c0ff83a72f3e1e443a08cb70aa2163c0fe822308fa277c49b8ed72ebe004435f893508065aac0dd4407a9ce125c3c889152946012c3b691390e76142c97b80cd0d5a1da417c89e319390f4e2e989728273539c09c84a083771b04206413983fe539c2c783a703fa06ec3c887410e86277c10087b5021e249c20385f929ce07fc026858f03fa088c65b95e70e865e7c3c886c107a604e42844407809a1ed4b4486b70d821afc2928407126918f62c784e9807e043c488427b838608c20ffc7912ebe07fc27483a7264d07fe13d87911bd207fc0fb855083ff37a413d94e70b1e1e441d381ff2bce537c0de86108b9f3e046478b8a89cf28ac39d427b82c60e9c0b7827b0e86103635b852487a7149435b975e84f7144480283a729ce163cc0384e70f6a05b40b192b726b6173c24b894b0bee18f413d876f07a509ee13d8231130a103213dc7b504f514263da94e70b1e537caf3850904f709ec94a463d874e539c2c798070f6a252c3c885070e861d04af386bf046224d4203896a8b9f4d6c1d385cf196e14443da816d29ce163cc0381630942266423e8507080a35b44fb892e8b9f40141d394e70b1e601c27388670bee4d6c2e745f78bea) (ReplayFast.packedGroup 6 0x146c28a84c71d723eec9bc8cbb0a660d642528c1a84e30a1428a8270850b5f5c36b82d300ce061c3d78ebd0a3a013460f86cf0af20adc8b19425009a122c60f86cf0af2129415b82ab237909c636b95a12fae0a1403393d7060e061c3d7830906fe1d2428e804d00221e54215860d12c22434367851b0c521c5c71c869722c611fc9bc82ac821709c43f48df5013b2d3404e810a8abb15845f7455396d22f6a2a1c59d0baa371472a4505823625920d3c7630e3105ce4a688a68083046c020887b034e05ca24dc34b2d2d122608d824913fd10be28686e485b7395416d8542883f3d1c20f8ee908a23d2a20fd4a31e7e112c7a54409805633da113c11b1cca11a414d849d12b2286c282858d044d0a6e23484088227044c86b413b808a2622089c13b2a2a1044021801b009a0a6c23c8f7302250a6e208804302760a6c00d804d08f23dca14dc411003604eca8a804d094204ec208801b00861d843ae87ea8277104479c84110086006c21780d30b3a154c5a98489061606b40d2829b083e04ec515827f1472146c037849a8277046c21785530822006c0d6804301a616740d2829b027601345028834883f133420f93788913104400d842f035612222a9c311060a122224dcc7f19b25ebc65044759b023f02089c411003601342529289022510be72284108277104400d804d0276001c217813b08ea25e4208804300360134003848901222e34a3994571476502c66189d5060a126cb8e930888eb104400d804d02762e34a398007002206541868d0508ea154c8b8905122ca32c482445538822006ca0596e682771044021813b03fe5f74244c41100360654695865c88eb104400d81ab085f104402197dd20a904ee08d841100860244031830d0036502c5048979171a4c7c09d8305058e116c7fe442982362812208c411276e0a8c14b912288233c947a48299276d0ff6aa589a908e90ee6b6589f8876f192caa58e4c8687174cb1c42e18d763c1214dc11b12a501b6325806d128d0a4e5358a85169909962f1829a82bf46ec2f091a081c3099407080e50092038c1e780d282673d2c8e791d3238a2c0483140e184ca0124bee826504ce01244a5818b01c2041c084804d01ea04cc2dd85db0baa0a4c1708bc312e2057c69542e19e7645fc8be9117130e45c2149c04d2e4a0d0a099d34104c90386132936701ca0384114821b01c60994024830d116a0c14133894b027e04cc090937909e631bc1588cb30552451c8a4915520960e1c2e3896c84cb0394070802b04ca0b8438696150526046c1db429384ca03944d481092c660b0c072810704ca26a408482931e963d0c2178f40858717242e191ce8527099438685a50212086c16183b90526015c3a7912485270a4c16143b9821203d41fe83b92dbe447a1fec02f01ea197c4f280e513520ee4217911c87731c342d2821b0e9d0b0e07080e5020e038c13283b90e1a1694084821b0586015c3a7912287733b84a0b42c381ea4c12149c0f505424c12132c10701ce0394084821b01ea2214b6982652da20a4c3a786070b4a27b402c82c3005e0a8421480810cbe1eec3d29535245e46ca161c2930212086c3a785a5110a039c07090d9085e10948674293820e5b4c084888504ca5b44b65802b01ea505c55582610bc60a4c86c90b90882197c2de8e990c3e25ec4c9899113ca22bc02587f3129600b48178307026a431434490d2852703d42e196de84cb046c08396d30212221407380e501c2086c111802b01ea2e24555805704ca27b41dc82c3005e0a4c04087bb0f4a0ff48a682bf23650b0e16190d88773046c4ac84252cf20ede4b2860e876b122425343ab922e1fe445b86e709be1c943514315af06167c6fe422ba9ee3542112c5cd000908760cd81d9029d07f649a8a6714bd046e70681fd1c6a0874af6936703fa38d408d8e412bda33746c586e1075636c448d85cd13d21fd43fc8819116e1a9471495a50822382a08dc1fd1c6a1bf408d421d844a57b4115821d2b4206bc2ae422599ba57b20fed5ed075608ac1db821d044a0ed42fe82990e62382c18a83b9061238440fe85530d6e1574abe81ae877317f43988e0b062a362cad28e292bda39042df86e70d4a232c3fe891726ce36c218ac3b9076a0c54185830f197a27da398d5ed0e6213c41d58325053217f41dc8e4112d21b9c5e5473187560c9417695ed1b1627f45088e410e621334acd831e93fb362c1d5829913f92846abe95ec93fb08ac10e83b91a8a06bc56249f792d2116a1b9c02b06e527c63478dfc8fdf088c0e087ee93d717bc67046d984d224ec32686d905b9270627f958693731b9c1518fe89367066c78a49b187b604a474749ab85fa032a4d2c1291421266e3409400931f075c7e8498d94e612145f3498baea629a2394c7292145262603480908bcf0f5c2f34987806218e44f24983841a226499894f28d974c5444d88d10f0653e436597c7266925f66008bd3177239bc5fe497787de0c824b8c5290a4a505497088f292cf48bc7bc94fb09c60114087846d0c424a4c6d78a0928ae023c51a84a692bb011439f48e1809a129a462c437089211444ab925f2bee490221bc43726ce3eb221bc437202a111481042758b9221dc43687fd118a257413a443792ce255cafb900104de2384a7d8ef700b2245400483ed07d640a480e800d001e)) (q (ReplayFast.packedGroup 6 0x1ec76b851d0a2616341428163037a151423e41bd9ef22a0c3ba41b781e2430407c8f790eea19545414185809a10b403d84a1030a1934124851d0a26163414292c3259206dc0c3897f0a624fbcbaa8dd4836f1284326813927de19a49da97d1037e4d8c36f82ac830b058c0c2824903f60a1410a8519161e53ec9b841858a32528c0c281ef037a06fc110807b050a058c1248215009a1284289858d0832147409c86ad08523b5c158804929a2122c2d785db174a0a340db96cb02263db2245c04d08e74de44334185885a01ec142816304920134250858d02721944298823100ea061422e848a885b058c124804d044608a451681fb0fce058c03d8a2d0492088c0fd822909260134250858d0a3a18f45d2845d0c9a19cc517894e883314cc34984730942193420c428580f6058cb0d82852f3e146412481c1300a1634289851d0272013431e95e30d5a4b042a286fb0a8214fc5978959120e4e4c2de849500920c7c216965311d621ac6528be8850b1d94732946280f7541c0b185130a3204e412481cf009a01ec0e094652c3660143ac8541098e268caf19587114101ee28e8519027201ec48a934f244e3de4221407b8a26146403d84c50986003c00e85ad07da109c913407baa0e058c28c8139009a01ec4d19063238a1364142407ba38e474c004937900f51066b6095cf0989070e47680748307144c12481c30306088c23884188307144c0e1829b0b1a058c28c81390492190c11886ed00e2060c23786fb0a7e1174386464382c6088412481c30b1a144c09c81bf03821c3403481ae8387058c2898249009a070c0d280692b56190c2d286b303f600fc21441c3849216443ac81630a2614640d78545161e06149a98d771b1e16942d38653038615047bc448b89164d9459a466784865c3223ad0c108e918fe3cd86728ad70134008847100d2122220cc071081510266f7831e823b10245f440e18232038408e4409805633dc026856b083215ac2048b1119e910262b58c6f009a102420cc3471629102602688a70812106411f8b1488331e2401596b9107a22f4671863f0832120c33348a7892e09644544381877a2d3c1c68380910b2d84016862c90f70ab4389862a90d73c0c831933706ed15ae2b5886b2e4a331a330c637177d15ae0268b15198e05a412b86610ad6505463c466182d24d6463f802b0c6a31ea2b5c24117720d340158c7b0c0a198463b80e70ad611fc5c3486b99ae05a463e462dab720164a9c45b990d62cd42dc89430c591cbe7e2872f20ba134483246c791be1b1a1afc1b306bd195632a92c28fdf105c0178e848e5f3f1426984df238d007e7a191bf20b643448db85cd003d071e756872f038d046e08d87ee90eb046c4b3487382363232331c11b0cc520be08d882e8c07046c301484d8236283241ac11b11711aae08d86aa8167046c05940ad823602b23f3c11b132913a608d84e88d1b046c346463d823618f2334c11b0cd1056e08d815a879b046c1e6411582360452058c11b0161070e08d81c282af046c0ab40878236021a1bac11b06e91eee08d8b228f6b046c764473982361ce2349c11b0d250df608d837c8eeb046c4f144af823612ba398c11b0fcd062608d81888e33046c788471182362e22386c11b10e91bee08d8d14811b046c04646118236184209bc11b026d05e608d81788df3046c58346f5823629ea218c11b086118ae08d862a82f7046c0bd46ed8236286a35cc11b1a651a5e08d87b48d2b046c628465d82362932328c11b1411183e08d8aa68c13046c65345db82361822038c11b00e114be08d852e8b93046c4c045bd8236256a299c11b1281124e08d89368917046c4904477823624421e9c11b10e50eb608d890886b3046c48142fb82361a52156c11b0ee908c608d82308557124cb59427b823609ea142c07b152e33dc24891bc84e3046c3c78713120509ae03486ce843f5f44bc641a9843e394c1d68d1d0aca346a04ec0a9009a033c04e84770df61bd435c8651118d0276054809d269e0ada04ec11b009a02a4066803f00961ab413580cf128a092496085af013a2c2c1468075282e0ddc587854510e606bc1cd851f26a64d8457f884c813b1bf4bc685ad05f6206a049c7330dae1d24beb93d7009a004413880930f2a02740d49767061a1514380860d268a24ec00586f91d8106a61388093013a0c8437e8795009a00443a486b912dd027608d86d701261e54138851b27ae3af43a4804d00220c3c0b1870112c229e4342871108620ec44e24093afae024c033804d04e23824367976705b5024e02682710dae3af428e8bcf01260f0c1d8916f231a3cf415183e90dd9024e08d82710a364f5c28a84c72fae07445e7804d05ea1b5c75e851d030e17bc37e877107a6307c30986ff0642059c0d48685127e3adc1188dd5013a2ad489783b123222a1c049409d99763bb42529289286a27cc04e918684e3046c9eb83070dae061c3d783090e9201340088271179e20742c382850e222582142d7d727ae0c2436b81870f5e0c1c1388bcf103a145428d84c70b0e0dfc75e851d009a0f4c9bc8093091a3722138c11b27ae0c1c36b81870f5e0c241bf8ebd0a3a5f5c02682710f721dcc28d8515035a131c4af80671d721b3c9bc91630127024c1564271a7ae0c1c36b81870f5e0c2475e851d2fae013413883c30ee6) (q (ReplayFast.packedGroup 6 0x37da0c2c37102121bac6fc844b030906f62e886fd2841061601983711b7637ca084c1091ade113c14d412d86b21852084c0711ade3a0c2288e8a81bb0fe40598d62811f1a2409684b880e32454019403b837a3962019c0331ade00ec06e8901007650142ba94a326ce138c047807102123b1c7658ec31b9610e420b8ea9064e1fd2084ce432ee621dc3fe81850212107476841859bb6105c76d41099c8619fc01d89010ae615d408484391bae371c7ce95f71b8501c6047803b1202528c2718071280a390c2b985751b5236946d08da30cfe10e47ce8d9d2bee3662047c03b1202528c27180711c8615cc2b8808f1a7236a46d08da3021e5dcc392843910e206fc6ce408f80762404a519367011e043c0c2803b2946138c9b38e430ae615c46e58ddb1ba25dcc392843910e2371c0dfc88f0c42073c2b741859202043c01d94a309c6390c0df8ecb030a3b0a0dfc0390ae60ac44d281cf032a56d20c2c9010076528c27193990b3a50147218439021221d475441098ae61712047c03b1c8615ccbbe8d670b8a34ea038d2b7007700cc721810900e200ec6b98e8b1d06137c6cb8215087239da01dc0710076042448080331c86136c26a81851daa35ec76180071ba2023c3fa87a5016610d4205408f8ece398a038c10900e20eb404781bf0896076410ac047272506fe03883ad0212023c0238ed5086a4e4c755408f80e200ec721808f044e104443681bf2ee608542258e3c842b240476a8ec3086a0854755422780e200ec0188e430b962b7a0dfce9b08963a7a047cda3089636a2038c1090066390c2b985711ae63a2c741872500e222340474071806635cc7218e8b1d061c9408485730ae201c4047d5dd0add01c67218e8b1d0610e473b80331ae600ec084889311221ff44648071000e14b40fb822680e3390c43697731cfe1e944808e8b1d0610e473b803b1b2e01c410a8e7280e315dc2ba80590b2d00ee0848033007635cc7458e831a9e10e43668e768077042472183ad0076136c26a81851ac23b0c704872b00cb019403188d280770eb401d8d611daa042421a86cd1d5500ee1d683fb0896359c721844b00763b6c3758df9007e050c2e58e6900e23a7c1b888570ffa1cdc6f78dda80e3240408480110ae615c4bd88e8900d25e442798ed9011e144c68d403b9c8600ec2258901037e3a7c73497811d9601c40ec43fb875a24042258da90956359a0ecc4331d61042608481d907f62402084c1091c29089e7358dbe8213390c71e810909b638c2084c0311202390c1d68435022204242258eab044e3a6c05992f10181104605992f1103d102e75580711d350fee0878d46875b00cc6be844b1af50ce66b0844b1acd0a1605580a905090b26018803b1a7107660198d6e81bb1334a5140338066236422888f6806700cc22780331c2a4d9c06e81d909c60ce206ec3ad006603742288eaa81bb385406e80331c8615ccafb936707f60b242288ec31ba21714bbc42c98aea507ca7d80091d8e0b246ac43fb90a61eb4bb984511d850eb621e803281bb037470a844f00650dc62bb857529050d06328801a867315dc6e8833925d50376266959b03b2390c0198577256e37446d180dd067310f43fa8eab0f4a57dca0f94fb1d363b44adc8d60864f1e94afb82c9ab1a3a5a0ecc4510067390c14d8e8b00663b5426f92b71b5100ce14d8e8b00663a7cafb8eb108763b52019c2c91db60a6c7458e430aee3b5495b93671b52376c01981d905623b2c27194fb1ace56e442a841685930a6c7458cdd1b5200cc76a81d919ba36a472180191d960ac6bb8977280e313fc234840b189e13e42c780708537113476a428d8596385a142ce03014639da10ac4ff053506fe06081bda5e20fe20cfc19f1a760a8c6eb419f853e0a746b1418589b613846d1417b80861cfa059c5770aea0fea057c0af0165038636f83710559031e125804d0a421b94afc84c1038209ea062c24b009a006c0709559030a031c062819f04ce4d0c1f89341126610442cd874f02121a5c37a817b00de06de58f834719a5067e0c280c5018e013400d80e104962dac421839f04d21d3c49981090d2a1bd4ab5898506410616070804d0036092c8758edf064e3a941d680e5030a2daca34839e830b1ebc182875b0ec61c6419840e1aab2013400d824b110e061423f80e0830b0134443818511e618e40db8a89033e0e6c523804d110e061431c801b0cfa15847a582a30cc906de02688f30a2e04e445f867d0ace472a0cfc04d0c9e067c33e82c9110d067e026801b030a23cc14086b70f1a067c1d3824b110e0c9c31c91bd02121ed418d93431491067e123804d030a1e1c327819f06820d1c5ac85630b122264998951f110d067e02681850f0e193c44389a7280e2ada0c2c04d00562c34026802b068e0cec57d418383fe1dba03dc249009a04e428c851302c6060c03d847f0b1a0a1420c8185092a067c48a83ed07d66014006859d037e109c860872f0671067eb2685dd00f609240cf818709263b5c5e7419f80f6061424a804d0a3a144c2c682850492146420c8163033e56f482c8ca506c9067e03d8185092a013428e85130306163414281b70d5a04e412481630a32106423f80111af23b5c0de859b0b4a169c2d78427056a4de410a83590b72104422e897d033d085609c845d26c906f60c181851af2) (ReplayFast.packedGroup 6 0x2784015847906320c0c0d68579002203f401f829b0ca203cc041806c85370db416040fd805611dc1b0836d2d960ee407e8ba2850b1b0410fcdbb2afa00ac37e85d103fe55acbe884030af211e410f86490bd617b413889e1035a12bc05c97e906065bbc18c807b0086073423b427b8b562e4a133c5270d6a1482113c3590c25085601580111275067e10a819f2ebe1ac41d3822702c60c640b18249074e537c4ef8a2d08ba4e942498873007e25240338336845f04a45e6419f874e067c10a4227aebe4d6c09c8e45062e0fc49b383a70d6e1b0418689a10a464b844798ffc842b1424baf400180021862109c0010fd9082e00088ac83ef458c0fb96ca82bf45dc82d815f1e864684ac58dab1c0d07be218922e83b307648de843f239507660ec9195088a46620ecc44115ed06fe05682b6833f058c10041918b9e06165ca841e826b061c24440c981920c82084c471046102a60e0857e814f00dc57a899719a62a4456988ff1132083ca7a408f9a1a2a745bf8ccd188e1dfc042c7d9041e2cea038c4e52b0d01966bc849c80671bd41d44023833a4b0c4f54021a4a2492cae5908c800707bc3554001800201940de8032800300040848033000600846308e72804300040018e9b0002000c72d8e9d004204d46e180231b32137431740238002000c019807109ca04241ff80230866085474940718002000c74e8021026a370c0ec8e96800702a447c802100e223f409a88e30b86239c03b92ff1e6e0424019808f11ae27c408789050242066c04292d101ea000a047c0a7120a0614a2995bf011d02a60c880a9004201dc09a80330aee06fc1058ed11cce3b1c0cf8155099e369427784331d5e11a45fb420b837e064405480211c6238ac0ecc4cf139506fe0c880a9004204d408480330aee15cc2ba8dd71b96374405384cf1b06011c2778ce3141e33c4679840508d23b620c8c021026a15d40c88dd71b7213fc1518bea8323008403b81910b42247a0c8c57509fe2faa087c4e5138102a60108135006615d40388e871b7e395c74182a1015239fc27284ff138216842638de72a4a39241928bc6815301c47438021026a36fc15085c31cae02a401980711b2e13bc7438021026a36fc20b87f510da023c0ec40a9833604a4269958880cb000470d4021800204240108d4b11ce037472d402181520ce4000802111aa01a43678108804300040848033037e00846cc84ef1c3206ac0328d208043064409a8001015206fc6e18109021e008448b87fb0faa082c26e8e9a84170424087803f0196073c0a78195003506fe06e8108832300040848e9d11f203746b140a9826a00040848033032255f447e8e731b7e01a40548e1910b6365c72b87fd122e3a1a0c8c109006631846a7413582120fc401940dd821e02ce01080a2814f135ca0e83d48147043c00880a3007e029a054c8fd0212043c00880a3007e0a14053c9312a6e01ec2b5849c804704d4023804d2d2a008c0f581f1124e252c0c88230814701a4b53408180ca549a001c1cf2bbd00060008e2b00e2000c70a403b821e3b5c010c0a5014e2132001c03309ca028c00180212b4e0fd42bb85730ae200ecab5861704e2340c4878ce68077000c71b402180661bf471b400380420fe43d288af0bc217f4051803309ca1a3c48083f5021200fc0878003002202a2010c03b07f2215c3fe80211a76361c6a5402180760fe43d2884510ae1ff41ea84170042360c26e8dd080430fe442b87fd082e00c401d87c30b8217f401984e50aea0c3c6dc8021033e1b84341819512e100ee1fc87a5115e211442b88330f861704051803309ca04243aa820b04261d342ba8313062e0c3405982c900760f9c02c80dd1b26414c6c8802105461b840408683045e569c07a881106961c8c585839506aa362206ec3f910ae1f0c4e384dd1cc500ee69c803b09ba3582059c1090092099c1fc87a5115e17842fe80a300661394347890107ea043c00180a9845e4dec32d86e1094e1284ad3813912a235e406540a381520fe442c80a2815300cc2e88edb08963b42051c0330bb21674272868f120204241fc88570f4a1ff442280dd1bb62d1c0518eb101563de491780b30a6e11b426e827b1b5204440f89480814704240518e050152105c76b8d6681bb10d42258eab01670fe442b87fd006617642ce84e50d1e24040848e651ef248bc6e885350a6e11b4297827b0b1e02cc20b83388167194429440038dd6044a000c1090002012c72580328003000c00080dd1b2d000605980032ed621dc43787d710a20dc46f385770aea06fc74382270bc206540008400844f15dc74395b90036353a059c003099a037405984d31d05037600188fd0212089c047886f10a20dc46f3829b01ba353a14dc0330aee15d402c958d08023a1c2ef956a844f00cc1878e4883b300cc059830f09e23922059c109006637946cb40038006133c26b81d9011e21bc42880b283b307646c64185830a00ca0ecc033061e393a0c2c30f11e9000e00188450f4a21b4bb580b2800715cc2ba8185096612c4001859507cd06164378851030a02ce1fc8371021200cc05981d90dfa36ec25f8d8509de20d20ecc1091b4a23e46fb80dd821e564a059c371016634fc06e81bf9b7600ca0c2c86f10a20dc40598033007606146b18dbb1a7d061601d886f10a20dc408481850dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x94e10c84e3088a4702110c5d30bda4ad430a800b0a1a560a10cd4a307d60fb4004859b0016103c27f84491fa507de48a926924c207dc26684e309da496c07e909883ef0fac1f680090b36002cad8925a83933dfc7898f8b01fa3e120dfc38116dd04161b68edd119e041447d861a833b296417441918322174c30a93b513c25edcad0940b165614640df845b039227e40ce41c98bd256842a2847a837f1464a0289f522c60ff40b941918ba618549da89e12eaa0644a02847f0cde0d6428c81bf06d6458a0dfd40b02c9067613b82328323501495a8051009e0b6a0c7d0e901fa48720c4d0530e4e1ca20b7c4ad1e7905b628d8515271d057643487b082b7056cabe918082b71a7401d918120a24d9ca7d89e709c645e400d819511de431a0aad20501fa438a09fcee50969046e4ae8112822b564408a40c9a6ce1dba059c54519ba01d2046ce2704a6006a043d1d30dce473a040c01f005600446828080803f007c040d58f06c5007e00d801f00ea17bc01580110dee02cc306801b003e01d40158011027e00ac37b86fd011a18343ca80810036007c03a85ef002224344ec871702aa0a2c303808713a6002c00a818f00d610bc08d934526f203248b183951885055601580110036007c03a85ef0c1a1e5448687170dee02040cf815505f6055c17a86f11c724b0c0098a41060a014a0aac02b0dee00444ec8795121a020400d801f00ea17bcbde819d258618a440d8d76827f24ec17b86d8811b006c00f80750bde00ac00886f7011a02ce14482dd1afe03a428289d92a61023601586f7049e086c10c860d0f2a006c00f807500225ef404681d1207a24ec4b0890d08620eec71c408d85ee18343ca85ef0056004449d8961121a1c5c31482e3085d020600d801f00ea02049da85d52eaa17bc1d4958f02de05740b6893f25a614a429281f7049e064c39a81be8103006c00f80750bde020414482dd1afe03a404697ad0a0a06241e4408182da006c00f80750bde057449f86d7027e19340598eed016a02049b8413f8056006c00f80750dae1bf42f7816f0f2a18344f5813f0321007e66e815500364d9c1cf815b04421bf43ca86e10056541c0e492b12596138c53a801e839305541108795281e35dc012415b8442055433694050a0a35dc100827f26ce37c468f91632e62221a0aac2210c161e542e9802b0022067c0e4866d280a0ce436b890d0e2e33746bb97bd05f6055c4b082e302b6055424e41c983920ce619c97468393088436b87950ba600ac008973b0cee07244f542218752174c015801119ba5d549da8e2d1d8a08842d98526875355644794395823613ca1b8d36712ed0db65298ae715d10d865d2966b00e90d564078504865f18dc68c431ba57e4672170d12d24150aee14c90b6800b16fc150800483e346ec1518f4282ab280415d897882235054a0588e081cb45dc7a1905b232a05548db40c780563fcc0728111018e0a041b0835508fe12fc026802b0c2e595480b82e106fe127432b96350a860e7c0f8831b1eda0bcc44342e181ca044401584bf018e185c80b835508fe0e7c48e40e586da0394235937081cb0d5424e40c7a5e600ac3b883550bd212fc30b8c1f065e092c07286590516402c38880e70016031c76f92e505c1039632b80e517210cbe1aa8ddd0056307c2f4836d0cb211ac197811126e10cbe2f4828b097e0cba1b6c02b10050d86015892286ab00ac491802b0c2e0d5412c84970a2e1444015879f125a0b4c072811d0df2173a1aac02b2c5e0aee2e98f628283128cae941098ac2301a009c795005600440a086ad019e578cb9894a314ae182c306866d112a067c28280750dfa004c38b810928d21724776804708e507c615d823283d712740d3c0950af201eca9b415b803a10c4313846d19221b5c9618f2a803b11f48608e3e802700743368d79280a183400987950056004428286f70e2e06847be847d0446086c274871100e9050652b940500561ab4067857b2686145c03a82e1093a35a4a344109805600443b181a7118d032637a80c881670a0c64f40a38e0228ac36b8f2a81031e5401580110c9a4fbc57692c2803b00ac00e92b7010237040f881eb00ea07442fc85070211007600e87950056145c286851b076a0744339940506e5007601594a30166007400b95df014635c43ca801702b60ab40158011001e25ac009819f0ce64d4c30695850e2e01d40a0815705c502ce1aa94a30f2a00ac0088d7102b60ab405983610c1618349c2958326a601d41e6882f05c50d863ca83551ae219ca1aad4a300d201cc03a415b8ec61b540ad433980164ad219bc06308f9068615687170c2102060d080812b690afe8e982bf22ad0ac692888db24c504fe0158011027e589c32382b0864f00ac164c19f019d0b06275927481fb00e407e42b18e721bec2e489dd0a0214e2142d063238a00b4142429b9f5e3e6c815927f01fa407a142c72f20c6474c07e90d8843f43ec84780fd93d21fec3ea87f510da3504bd4855925b503ce015857a81c32b746258c2129f2311a041d57d0056020c3468ffd2afa174437e84031b76315a041c6fd2fa21744142821f2afa100c28c84e52ad6143c6dd89e1005611e42778def06320c0c5978319080606b44f085eb0c925d54be880830cde03840ab84e90581020e2f6864901061d8401f82da8107) (ReplayFast.packedGroup 6 0x1dc0168cad2672045ca118c72821b120c6778ce516263314676856d1bf60e440be86c9046a0d2c41d939d1176078c0ba810790fa221207ec00301fa4d9c00483fd22c62a042488c4881fb1f7c54a8483153d012e2768009000617fc4e6832a8013002425f857b0013002407e819f280a4d9cb29804b1c96000c1bb90d9239e469c7a5917f010e17843af4009820e03f403d819f280a4d9cb29804b1c96020495b94a3099a138c1d0800881fb03f4067410781fa012c725940500064adca5184e3020e04343b18a2b10fe14fc5878e7c821b14f46d78620820f000ca02804b1c9603f49b392b72ca6528c27182c9273216747bc806f020e25e433a8b8d076a127423e82290a8a57ea083c48d094e008207ec04b1c96501407e9367256e528cb2984cd09c6041c004802b2e0a0ddc9ac8398820f03f4015940526ce594cb8294a309c64adc07a804b1c96000c15e8133093a0ddc083819f1b9a3e32084ce7111e5041e9cc859d26ce3de4c0c875d0eda25d4a61810881fb03f4a0293672ca6012c725941500e600ac95b94a3099a138c0838109aca601340159687147a04ca083c377001300248ff40fda80a4d9cb29941505fa067c06ec02b156501ce28b94a280df15240848c08807304f4b0f40358c965b0a010d09523f2495c7bb925f1602498a004d07102aa4832001c0092732166c9a985a32946012c00180690432094c086810702f21ae2001c1b500424d9c5639367004206d407e800321b219d4b8281f6800703f401a80092732166c9a985a30b76528c266804b036a4adc037802126ce2454afb80dd04ea11c4237800303ca00e493a90652446076c0dd4039831e00e409f80732076076c882413f9e26076c7c24073831e00e433f8743005e01cc3638d410fea06241c9886d025204fcac44073a0e60a8403992711db21202001c1cf000606ec01c818fa1d248847ae82a1031d00e601c90a520763c4c0c4802f0e8100e601c910514423c8201cc129007208b46aa927105423e120ddcf8b221a49dc83282a12bf903f600493990b36528c285826d081e03f424b86ac831f487c0c7905281fb09b400493990b36528c285840f01de005410c93530b3a012c95b89ab0dea093cbcf85911ef209da01ac06f00424712004c06f004200d400480fc836b0884a0f40fda03e111c92d95f708764932004c03500de00849b3891500121334276822101fa074410c907324fe0a6c0da903b1e42443485a867f04c2015c0dd90fb2bee111c87f41bb82520f6c04d87ab05a906d600484ed26ce13340108915006a03f410c806f044207448398285039103f6004822109da133401a806f00424d9c48a84f5027606d407e90271df20a8414d40fd922a4d9c010803500121334276822109ea04ec0da927f01fa06ec21d925324aa0a8410f41bb922a008401a8009099a13b427a813b26ce08840da80fd2bee111c93282a103ed03f678980fd1f1506d67d7903b221a03f6094867f096a21dc3eb89c8806b01bc0109367122a408c882927524da002433f84cd09da08848519271025200d427a84b510ee1ff448b9204806b04a41ed9367220a00d412f81d1043244f478f8f8500ae27a43fa886d2f561e8cbd49161013614ac07c924e80df13fc27181ba804304ec037802129460fac1f680090b36002c20784ff1fa6002421e91ad2bee46da010d367122a03f486d936701fa435407e806f26ce0084afb90d0804303f4037936721a2008402593990b3606d4110827508e211bc0f241b589c6008407e81b5273216ec276936708723c748198a2121cd06d69b390d281fb00849cc859b0096088427684e3099a01bc48a80fd04ea11c423781b503cb4b949a980030d2a08c4984858f081e129cbd3850f04b906d648a84ed26ce0c8207ec0fd2126497492b9259075647da07ec0fd20ca499c7bd81291d2247f207ec3f526ce02dc9cc85bb036a24ac39280fd1e1e1d0484b40fd9e6e03f20dac92b24be3ddc9319095054209cc3ab867f025208b43fa87f90e4e562411a886d116e5ea425a86a5036a2d843f181e484eb09b424e402189c601bc01082750872114480395f7202109d680d9257087a57dc9254021922a4d9c1fa8221118a3444276927f099a01bc1ed82750042142c0e88f1f051a10f4171825f1cc21fd43fd87fd0faa0ac42f182f72bee3ddc931909525b6015c09492fc85ef097c1ed908d1ede49443ab867f0c621fc2158d1372bee44d2146c3db24fe404c77a8f97204a3eac7db95f7082e04a412f85c500ae106c804427587ea231421c8451051a0ac413a8fa72bee3ea213ac27501f90ac680c95f7201d0a367ca95f71f2509d638e82a10bf23bcc2348ef0804324549b383f50442231468884ed24fe13340378275087a0ac417180211eee57dc7b740218cfe133416586a70dc2097c21e83db09da138c150828d0fea21b401084f503a2350431887f30a4e178c0ca822520890b8e87e95f721f1008601084b52bee04a484a42759a2249fc77a8f97204a31ac7d581290eae19fc31d958904ea04feabd8195027d094e180850f043355bc2cd95aa80df01bc22284491fa901be129821909da4d9c48a804b2732166c9a9844505c6142c13695ab05f20bf40779309039e1bd486a91cd20be01bc27b42e388fe08641108675088a4d9c09d8289984a5c1213bc75d1001)) (q (ReplayFast.packedGroup 6 0x4a74a4b82d880330394002801903210016002802f20b600f403891bf09c2000c8ca407181ca043c0078e4b03b100f601791bb000a04fc7a1803d013601c415191768137416c00291bf036a3e42038c005005e00f409f8f432376468482d802d099a03942ec917702be066c4e384f50f7e01c426387d302420534189918703ae3f441f9812c807b416c8dd90d10b86097c09f8f371e86468402c83d7005a03942548e23082e0af43f787f50ff61fdc11e8147032e1e943e087a90f461cec06b80a10136084a017d1bb000a1334072813f1e8603048688f37005e45dc01e9195009e0c548d081270dce533a060c317000a46fc0728c67232a136c8dc400581ca03040aa8c67000a416c0608155009e46ec8689177024a049e72591be824b170c072813f1e861d9c37387f90fee22dc3d4955d137245a449c91a08183001482d813f1e8633748ca8031024e1b8437e91bf0b960494060830b109235948b44127800a416c66e81250baa060a092d195027e063a002c13f1e8600140cd9176800b04fc7a1812521a204f48df8127000a46ea093c17501ca04fc7a1802d02a61f4c092814302a2049c8b4814f098e140c71d8acd0a2a39442898a7d276a3b144ea414fa1a2039409f84e3029d05d6092813d237e434409f8f43000a46ec2e9814f82f2465209ec12521a2054c3e9813f1e8600b40a8814f024e45a471d8ed3061246548c38c61131d04960a987d3027e3d0c0168125061a05440939168824b039409f81b502ea46ec2ea81b9027e3d0c01691bf036a030442287a502ea46ec2ea919501ca46843969169024a131c58a84f50a2a4c1c9da911e824b04fc0a181b502ea46ec2ea91bf02a61f4c45b8f43005a46e409e812522ee1dbc370851b0a2e053c10e86a31632076c1e8415382a621243fc80e5027e3d0c86881bb237e139434781bd0bae105c8dd86fd29c2185c361800f2ad609c4bf441bd968e46520ddd0d10ff204fc71d89e882a7212409f8f43005a03940a991bf18ce030606091948373168403a9638836b319c07241538bb204fc0a981550dfa1dba0a9c0e509ca566a09ec15120b50396072813d237e13ac0ec413d827e3d0c09e8153036a43420c8d1b9232a112c8de413d827a054e9b381d8827b43440ec85cd027e3d0c01787f9116e1fec3ea87f510da46dc33f80e5099a13b482d8de1237103968db813f1e8603948df867f027a434401785cd0322416c09484d903721fd43fd87f910da1f5445b84b702a643b42ac91b8837304f486880e5237e04fc7a181b58ece45da0c8c13f1e8604f486881912376105c0c891bb01ca46fc8db813f1e861fec42592b7215246520c8ccdd03b1063e0bc90d08313337422141799c763b4a0a4c1bf169d04f6acd81d881cb46dc09e80e5062e052482d40e5a2ee46dc09f90d11c76039482d817919ba4654187916928a61fd440c82ef064a36ec88f4179807a13c48ca40e5827e3d0c868802f1c7645dc0a1819b01ca507c8dd89170ff61f043418003234104f609e91b7027e3d0c8bb8e3b03e20a5c18b86fd283e447c82d919503360c342ec8f09062e416c8bb91690d123a8c18983232f8a16c209ec13d20b613c48ca8ed3062e43420aac13f02ea46ea09ed1b7025204fc7a1802d22ee066c0a887d10fa61ef43fc813d2376118420b91952b36434209ec13f037a04f47a1413f83b256840ec957d237e04fc86885cd03fe416c8bb80452376245c37387f9116e1a94a2f91b6827f3ce40ec403d87ca110c60d83e5027e46ec868803d008e288c0cf8bf52372159c0aa413f983604fc82d4175a32a3d0c2fe803122ee07c40aad19502aa416c2e08ed321a245dc0ba91bf061a45a40938afd08c2065400d8f4282eb1b9c4234155a32a17041f38ed31092434445b830b062e45a48df86811d4245da0a4c4d72b36465209fd0d102865c2c7699194827b1a0c8d0412da3763d0c8b4812702864654b858460822f133482a93a30b9d00de123803716e103be0f681f30461031e9b28358805350142e983ef2ade4aac9b383eb001a031c015866d0cde245400c80ef05b600a4ba69163095a146c0c840ef8a0a04b2063c5d307d6185c28b86170ba64aac00694050bfa129c24e80c701ce0d0c60f89733032109c07789d113de24541f784a712c604fc23f813d022e0a5209ec47f027904fe3c692f6827b336c08bc37f06e103be2e9897326ce55bc1cf405d8dfe1bdc0d0404b8012138c025805d02e6146428b825b29661e6c10b80ef02e6541c0158095131a043408b8a9b154229a43c281b91501045e2428b7919ce2c4c05e855700fe3bd2086ccc5090a2a42077c99f0a8200343b292b50ce1017602584ed09c6000c325890f2a9611ec11180ef00ba052425e8675044615043b192c7165e002410d81fb045200ac00880030bfa51a44b095fb28e6502c1d88e25021a2a845518a9d15220dec534410d891e180202ec0030096192c23d894714e216942ce862700ba03f6282861480bb19d4025c05d0096123202ec04b0012138c00181732d165e1c3b5875d0eca0174275897501f90176ad092b500ba00342a0861081fb1dac026800900065904afd404b8012000c28585190a2e096c02580fd2d9a2f143bb875d2f0e44ec07a810d199e33ac6878b1b19fe2d0c7758b5f06960f1c2c9817d0d924e7445d81e3106e) (q (ReplayFast.packedGroup 6 0x24540018029004a11fc02680f50a520fb41f581f5001600342cd859d056a0a3ca0b81c5110e08ca030c003004a013476281931eaa14341f683eb00160f3a012c259005200941429415092e01342f88276804b1b841428073092e12fc0f480e302ee00947fe89e7218e3cec8b9802915f100960398497097e07a407190eb0f2e0a14a0a8215009a01849b88029122a35240124061809a311403086d7110d0a169b3825980e6177210ac07304b212fc8594073850a01cc0268497282a0a14661879720861b5c0048215086207ea142d415009a00241b18cc284ef0134015836315662e8c8bf81390ffd09d624294ea84e700ac6248b99071a337a138d0f9220a10f47d5426d86420c7c1cb95a284d301346858b831542334468781791895098600c802926e102ae55780ab1fc5097e6858cd119724e345c1402391d2008a041c6fd0c2e55ac2f78083122a01d212ec39d1ce9096e336802b00220d52129c237077e20fc3e587e5017a28cc07b8abc849f01dc5d2424d8ac24a9a0d9c2a9280e547c0d983870e8e55020a8c89702a1092e5d18bdb14e62fd45f3898d1e01091e2938003253d08d6712802b2e0908560fd922f0bb9029e9da884f0f2a21e410a890c80d7356c035408f943e0b7c04795ff014e2c9c5b6409b8446531a035c28700d6026a10cc219097e276c04a422d8942292a10cc4bf091a086400c413d827a00620dac5650369088611f8e7b1861087e66883911705081e30383b682df006c0b741fb863610348e58435235d07d63cc975a806b11fcb82803514e9077e77e84e11e4506e6687834b199d068632088c2820f01341b140ddaa222e4a061c17b022502a62d288a480df02840cf806f0ace2fd2037cbe90142030cb2680a1018602a403740c397ea15845f78bf50142030c5f8863522fe145c03d8362818702845fa80c32f66541c23f8a7317b62f9c06d94dd1745030e5fa855d17ea030c2b38be881872fd4050851717e65054026802b039e15540618acb0aa60d2c5f6850b038203740fd883b0fb621f44688beb17e205f436488ab06b64acc6a8802d25b61f3cbd440c397da145c5f99415009a142c5ed8acb01862faa06ec24b06fe3572061c6c9047e0d2c5ec91a902860dfcbcf40a181ba3b9c0dc9415009a00ac07a81a106ee22cc0838be51692303c56a8bb304721e2470e80c3014220ec168851710fa2fcc5b086c913f622ac44591a8820f037477381b9282a22cc026802b01ea06842b681f5168a2ab45a685170ef605f45f986c9166e202c1a5823f273a26748d4883b020e08aa0dcc0dd0371068606e8e5f167a15b460040dd9672081c06e8ebb0ad22fec0d0821f07d205320d0c1a1009a2b3c11a802b18162f7c5d6942b28b6030c31c899d107620fc41c8bf910fa208c3f2886110120b3c153822d0362072c0ef8bd502860aa45dd86c105020bac13c824717e608847c684f308260f940388456848f1c4c3c6850d121a300c19e8329179108b60158c0b28b620ec43e804d159e4b1c25484bb180605f4b8284fb0ea651ea110c4a909760d6c60140dd8f220884b669415092e0372110cb390aae2fb40678955122a177210fc7131755081e2b18b3883eb142c59f4005894e00120e1c8810f9613ec1088207020106ee2b69443072253b209ac70b1dea39e47c24121aeaa4ed4b738ad906c503360048074814b28fc0dd406582423efc0ca9588807700ac067804900564e4c004821f0056012406680a500221ab44b5803b268618fc0e1824907a604d42d38d3100c904d6024802b00221ab406680a5026a09244b583d32686515caf1803b0c7e563c0e1939300260024003981f07e2067ca318117099613cc19f855b0571070e9a1867480774d9c024802b27260fc46e0803b0c9a58d4003831d268228b44ef87652a9e19342cf821f04923f3c9d2403b80564d0c33a8049272637040fa803b000e193432481c3043f0204c0f40c98baa032210ec2bf21b500c601883e6843312fc25342178f022e3a109c2610bcd07c624281f081a310c4068420d8baa3c220fdc23f093502c611180b083ef09bc8b141f3862e1a6a0f8c55708290586179816083db004447240f7846e03da0f2c78d09cd078e134893c83b712fc34640b1842e02c20e3c2f3066106fe0df81db09c2071a0dfc2e1037e0a7c15d41dba0a2076c14f82992059076e81c8291208d075e5058fc6839356ac0e88074837f3a3488541bdaba22a2c0618a6c8377409c21b8eb48373299406783a11fb106d647f8ad3041e26ec44c41a18e261e4a0cbc5612d1d06462af8f17130616120c7c3930476159431b86610ea251aa0c1c4df09a2077c10684fa82f30e3415541758056536ca7d404b8032012ca7d415fa82a502c25341558052507c0258018829f12940a74153893a05460b98018829f4a2400c414d894e00620a3cd27301904fe3cb8a42827b5c14a578a7480db12fc00887950c16183423c809503fe1bf437b806d0cda205420480930b7901b600c860b097e025428a86f70af218343ca801108fe04f432581a100d904f625f80950a3a54fa096c7952e520932093cd0d1b36334a092c64d0c92192c56b9678821f11fc24689472a7d03963c68602818330ec0158a7e8143142c602409b8c0e402c23d407188fe012a034c00926ce4adc16d403d80d20cda017c64101b2) (ReplayFast.packedGroup 6 0x1cc201ccbdb06c65b9c01c806103a2119c03a93672f6e505a030c02b15223334122804108fe23c466880390b1622743e4889910ba4cc444d887d19925b9c1b18bdb00c2192c0598b6d179e01dc2bc851f0206050406a80d9016e11f463487e12fb502ce3648245017a158c51981010546035410782110dd211f40f084fb082604a426c89b308a900e602096e706c611fc4788ccd00c200ac54882452b9232ac2c5889d0f9203ac28795f9007202cc5b640398e9209245e7803900ee50b429840ebab9232ac66688f108d2000c0598b6d179e09ac9b840b3a80e30ca030ccc500562a4406d8245030e162c848889d00ee1f24b5581010e4230ca020c02b003203145488a250cea196c50e81210baa166c2e985d1003203145ed836300565b9c03d85190a26331c0e4810d0c9611ec1db822301d602cc0c5804100c1039e9428ba281cb097c67c40c5818a0d8c02680a301ca123c68540e5818a0d2411a40c78a1e1b92062c36300f6013406296e70146031c1a48bf5167222cc6fd883f0fca1f2c2b680bd01ee079c07d8143049d031e689807b170611fc1fb84851a1e33b43cd92ca818b11fc3c887eb06c5028e53983491541013e0b1961a804308dc1218b6c801f003c010804f00a2245418f40218a360fb2007c00f0a3659aa007c51b29f6146c58798050a2a146c2638545161e4b04062800f2b36074c28e80e501460084063836701cd0086144802081cf174c37f82268147151409b800f0145039628d851d0a9d03162a08b2f0d3221ca007c5150a36131cacd81d30a3a06540418e4b0d223184abe8309035e4b040078d7706061adc59781a9184a5c1484a925f21fa495c0c0822e81475c8c96093de81332a44539834714c50186030829112522ca2030c061013213346e980a300ea00ac04a89c3064209b446e845b03b60572051c3730a2a131c64a4061837e01840628219014603941488f2909c23bfa072c1df1e35028e06280a3149d031614e82971ba5028e0ef82911e6101860df8099018a1e7c82880a300c2038e04a847902d9031630b81be8147414425f80619eb6138460c40258032005e0308017004a0134636401780c2005c05180610746041c0158617004a11fc49740a38e86018601280a3005634240518061004a12fc02680c504ae405c0b49563072e045407280e70c6e45fc07a8bd5160a0d3465f40c5804a4c940268abb08fe00ac08f80e31999028e09180a3018a0474ab1816904ae405c030837f072e041208ec0c502d2095c80b8025009a00ac5f889ef2ac617c408985271e4e1262062c47f0146018409180c5031e15944cb802b199d03165b6847f0189028e030847f009a04740a480a302ee2b047da8b76814700ac0518cde82ef018408e804d004a2aec091802b121611fc2c588a310823874669414980562fc44598b490da62f9208ec12300c211fc0158169023a2fc45a48bbd04760ddc5b9411d82d2095c80b806108fe0134015811d17322b045ab8b9b0482064a08ec169009a00ac08e8149165904760b48257202e05dc0b48257202e018423f802b1a5e04743658145195105de23f823b005628a42c594310c82320c1a687ff0b6d048e030847f005631245a6823b02ee2ecc0918c3f04ae405c0b48c63183a064e302855082470134572847f068e048a0bbc17700c2064c5a6802b1892287c9ab4193872e558a0bbc061169a11fc56988a3108237ec44e88bd005631240bb838b26ad05de0158c4908fe2e7c6148257202e05a461782171825052602688fb15dd04760158b99190206cc66041178bee2b4c44c93310aca54341628830820b11fc026818f156209040828751032d041623f8aa91182227c0128241262a54a433040f5804a31c401284bf08fe01340158e6f05522c946948f33068a066c2938ca325b2412a073c0251a1903960128c4681c7230c3a88c471a1a0b7c19740a388fe00ac62480a3018b0e3c4da40a380562e64139866a80c3067c030802b06ee0184039c06f23950186062802508fe00ac0cf955922fe047c1ab82e71f0d005e00b9359004a067c23f86f2802f0a0403084bf002e01cc089839f0a0a1c4c0f99345001e0392039c50d0f1a0a0435b806103a2079428286f70e261c549f38073109e27ac17a830706f901ce0128420802f1e3414086b7002e3afc15687150e260f0c9ac819f009a009455d85fd08fe00ac051811d19ee052403940a380561e7c0308116802f4d643c682810d6e0184012804d074e2aec07181990be20f0c515975b02260c4436880a30c1e0b4c00b8c590239038e1bf8061004a11fc01585fd0a0a1e7c3898117023a33dc039c6410a7601ca063c5d30c2e1bfc063861280e717cc66a4061804a01840268521005224542938a2b04ce4d9c00484bf256e49fc24e84590be2138c001802b01ea01bc1bb82c1214649c47c280e7160249b2030c91500060024012849d26ce00a41f284bf08fe013401580610406430420980730a523c1c1e585870eee1b8c037837708a6218c42f8841113a160c5678bdf181a2eb411f862480e712fc014936700c20024101802508fe0134015850d048e23cc6d68abf02c9018603080730a1a0da407140e7a40647bc3168f5281c70024012849d01ce4d9c01484bf009a00aca0b86451d4a095c050810522f501ce03084f526ce002425f92b724fe)))) (q (q (ReplayFast.packedGroup 6 0x1a4006803f009a4dc2034cbff092a05d40d2879b0a3a01ec2c7802b0f764dc4057804d884a59e4baa867280470c14011402f817a09d2000c07b0f0a0ef459c80010ec61c0c02687130e2a2fb45e89461005e20dc41493132909013659c83bd17ea22cc6fd94ab1009000637083bd000201ec59c8243009a30c441d883f0a2621f43f28beb2abe1b2434e86a117ea1e4439e837f073a2e8c5328bd103065102017c23907060f12000c0e706c6013404480390002073c0178cd118d2333c54887810c8203640108810805f00040e78363009a022401c80c52cfa02cc1a48096800300bcb738363030e028402680690002022401c80c701460314b3e80d1170229a45b182f3038e0c6413c839d1b9e18dc5c240d1814601ec0cf963b196a2084b5940a388ca2db2017d6e706c6061c05080890072028c063802f19a2333c5b685fb033e334a017c08906c600e402696e7030e02841a980d10146031c15480c52d6603ac5d2807b00ee2e045348243005d031e6348c7506922eda051c04d00725b9c0518c7318d22a34062967d28ce05e403b8ba518e1028e02680390146333c54f80c52cfa3212051c04d01462a4424891e4814703148f280a280030224b7387630e061d940638a0725a60354ae482f30e2a058419a8333140608a413c80df0c6e00046688b1d018a08fc1c781a081bf00e4b4340018ef218dc00080c5071e203410481a0800319041d98cc90d92037c0008cc508fe11ea06aca0707664b4c38180392dce035406880e503720d2c320878119560aa42fd8a030e26332ca3c882d1056204c10582d70d9209e47628cc8818f1d8c04480392dce01340c394731d7a028413c80ed182e31245408c330c8203141788077018d03b604487632dce3af44e98187009a01a4a4280ed06125b2a076c03901121c0c3b196e71d7a0394026818700d2274c10e86e70c2e5b42072ccd11a1e31d41028cb881ab2c2458d8205160501a61b180a12dce039c06a806901a23af417981c70ec605ec587837881ab5b9c01c80a1060a1ebc97083310ed607440bd8545174a26fc0a74069adce00e400880d5011202848c6806902f65aac79e82a3012d01a619193b122320c348c880690b7e1b9c1328f3c81ab5d5410685d515b101a61918def02f6118c03440d1acfe067c4104069822601a48c691852232460c8298c8b0e1d031e6198ba52d565b1435e40a1adce40f4044803901420c2c18b92e106621dc4083800706c605640b58163271e566c06385cf1885031e0638cd10e42075a063c039018a59f405981d70b9e0a4a059caa118ea32145c140a186c6022401c804d02c6185c04b96532b26044a04bcbf314e62f6c5328f83176e1e140628e6c811300e4b7383630c2e0654026818701425aac1d78089174a0954289865d01ce0e247dd80b3012e2dac5f98a7317b6299459c878528ce3f5c7e687ef1f4102ce0b3830b06225e14a4293b10b3a0b1c3b18283055e375204bc363009a00e40628a910922333a044c3632dce02840c396ab0072185c0448b6b2e0a1bca044c0b301d60d8cb73818701425aac02680390c2e039c1349425012e02247eb80b78e420d245324089807202242a9838d018a5aca059c363009a00e40a740a186c6013401c8077014202cc03d814e81670d8c0268039016633445ed8a91199e3314010928a81670d8c0268039018a028cb3e80b728ce039a050c363009a15e4b7380a1050607b40bd8eb90dd600e430b80f10cae02cc12a807b0a32144c29884670362430423d858d01a23ad419680890aa604c418c80a32cfa15a41bf9796816703c4b7380a102f61bac01c861701ca572406380b30aa63a0407340b386c6143c06283630ca2070405940c781d65b9c1b180a1009a3ae407295c901e215e414181ed0072031c076850f09fe03dc06280d52d660d2407a40f78c2e154c6688a91199e331c1b7882481db5b9cae48363009a11e42bc81cd0ca103ae7a88bee81cb195c0788363009a00e4b738467137d028601c8363009a5b9ca39876b05d203b41ef86cf01e208b4172408587365da2020d5232cfd00e6b738363008211fc01c80852b92028403d80d5069203d448e40d586c601ec76680e6814300e4b7380852b920284020847f06c6144c059c0eb016e0e0c072834912390286042850f06c5021601580390146010423f83630166021403b80a102d603541a4891d17de050405e8b390492117407ac19f15c103560598d0b01425b9c1b1808508ce061c215802b0af201dc47880390146090c020847f2d6652c4848837f113a33b43e4810301fe222406a8c75017a11f45c187dd2fb50286059851e810b00e41b196e7030e5aac05b80b311e200ac051804108fe021405085631e89021604280e681d72f441a48cb8816700e402096e706c601ec28c80b701662e94b3586850bb902de59c8349170502ce01580a308fe01dc51987c7266202f40ba849503d6061c21584790af21e6c03d86fb03564dc433d84231a6e02cc0508569069233e2059d01b1f2e18747fc84d7196500e602096e706c6061c0158a91007201ec24a879b16da02f4289806108f210ac0f58175035601ec5b68519198e1bec2b48d2480c300ac548807b16da02f424a8cc5004209d43e393310a261e6c12a8187174a14640a181592cd61a14663836126e215a409281e10362) (ReplayFast.packedGroup 6 0xac58780250082023a03cc0131f8d00be0128a33152100ae012801f16da2a445ed8b0900fe28cc00f8b0916da333400c87c9113a2b4c98a8cd3009e334200fc01f077a0064012807901321b843c28039005e00f4058807d0f36125409c85f50056027c5398a63047e30c441d88d122e645fc31d80af26ce3ff40f7981e815f3cec370865b218e17c442186bf288a58848c086a1015d027e012878500320ef43708039013e5cac33380bf0959027e24a80db1626031c5f3407d804a02ca017c3bd01321b8401c878500f2007c00c8025013e521403e82ed048630c441f88370f9620a40608b7f017200bc67440b98486192c05e8667041e06ec686878f01720ab465a870307060d7a060c4950181027e00f8025012a027c059cbef018a2a7204fc019092a1e6c04c83bd0dc200e401280950f0a01e479d898b012a45fc008917b0ada15a421c802b030a45d4357887a8133007c1de8019004a004404f8aa1153a004c28e80990a2e3ff4a0f8d04813f007c04f803d016202cc5f780c5818e2c62059c09f016200f400c8495027202cc28b8081018a031c037917a818b2c7c58a856722f502ce1de80390189027e00f8025013e02540598bf3018e2c72059c079003e0ef43ca80b30e0203445f78b1916fe0d1c35d83c319ea1534b25812681a31e5438080190026145cad485dc816700640098795004a02541de80110c1a182c336825b13b203f438b83b10166031c48e84950c560982063c34727d902ce55c80bd1249027e1de8093007202ca03cc01f077a009436b8039013e02c403e8079016702cc685407d816202cc54e40798f0a027c05883bd0dae00e436e86c5003e006412180c71862116424a883b107e2fbc50b8a1919fa147c5bf887d11a21f2c05e8a330cce01f403c821101ae05ac82886ef038613f409487a71161031e36b809f01830ef401c8153016700fc5d28685256e3ff204fc025003202cc36b83bd00721b742938495018a1e1401580950ec61b141918525099a03040e780c71226298c54c823f02fa164c1108c3104561a745b38059107620dcb1d802d0db621f44148a8f13360dfc1ad8709100e0d7404f89b0818f1e140128095077a090caf2869d0db60dfc5b380c700fe092a063cb1303aa2b72062c02517e62a8468993a90e8a33b2060c3bd007200940608bf31542344c5c193a9043e1dfc2b6825281830ef401281fd0f0a5794015869d2e3102ce36b86dd0ec62eac292401f86ae007c1de80190072013e12d8198803f013c00f80b1830e00f4b55401f877a02c402780250f1600ac2c087950dae0d5c00f87010d765acc29083852b922c0c1a38bd0809f00943c5802b0c4616041de808b0166013c55c834708bd02ce1de80b180720d5a027c3bd004a1e2c015804f0a965124bea83b0809f02c400c8013004a1e2c01586230b020ef402780b327ae0bcc1d896b281670ef4045833b16b502c6012878b08be00ae551802b0166030400c80c50a3a02c2062c243077a2fd40db8b1f00fe00ac04a80c1003202cc3ca80b1090a33bc9c385fd054a09e428b941f00e903065fa8243077a11fc0608b1f036e01fc38283c70422523a060c47f01662fd41de80c10676025c64d851b0a3a5f545e7854d1a1a0ec4a2440c18166004c23f802b0a3a343406083e3164e341c67d87e105bd030668680b12b8902ce05983bd007200ac0608d0d01620d5a060cbf52a0e01ec23f8495163e1c1406d8cee8167090c1de8039078e20fc3e5802b170a00bc67780b305be15a44879729092a33ecbdb850b04c63d3a059c243077a00e41e3883f0f962e140178cef1a262fd4015854704a626bc03f80b1163e5ca428985fd07823402058caa3091e3432010c245047a0084666807b161102be0158a971532142c54e40ab891a0532052c017094d028e9c981fa811b0d8c09f9042810b2f0c64c8d4c80d32fbc58c834d1a1500f60348085014a568401e4085812e563c01c406980d2025cac7803f010a02340518bac811b2ffc0b1802b02b615ec7fe408597fe00ac0348097010a2a2c32d958f018211fc0ca835706922192042c47f012e563c01c803f012e2ffc0348245011a563c03b825106ae05943c195d308c60214848889d186a1f24759810301b23052052c02b01563b3c7f140a398ba0d2461c408d97fe058c079808d06fe0802046c03f0492058c079955300d2023401580190cea27e4a8787b8811b028c034958f007e11fc049808c814705ec03480f300ce563c01f802b002216a433a8d0508fe028c1bf808c814709240b19553063207e433140a18162380418e409b94ae05ec0348bff007e19d45c68113281611fca39845b0465023601c8f1880d301a4046809a80db502c01c406980d2026c036808d811a00e204dc02b0af62ffc0d6809b007e054c3258bff0056004423c81a5014602844cc40a388fa08c47198a5d01f1026e04d80a18086279a04dc02b2d61025e0368068807b00fc01580092ade53ec46680030b3a01c400c849d076a00f42be809b068100f6a7d8071003200fc01583b5093a025c01e83de812f2334a7d80710032056c01f849d2ade1674abe8009008a01a4015801108da006c328881700ce044c5f9806f14ca0292034c03f15e1013600c938702e500fe01f804d2b4219d2026c03f0056069c221403f892a05d45ff879b0a3a)) (q (ReplayFast.packedGroup 6 0xb1a005c5a50b3a034c0059367025e00c60a8828a800300ac325801d26ce001403a867500760002010c01d000a26a4b9d80010ce900760028675005600140098021006202d433d83e117c626a400185ed00ea014c0e4806b05fe4b82002c013003a458c0159367000a01d40928a57007717bc9a285d5001a0172002c01d000a004c01c8e328063004c8b140058f3a0074009916328164d9c00d80752656049410d92c3000a101a00ec01d0026279c9b38ffc803b00c433d8be301f21c7c0e5846d092a40dcad78d95007600ac00981090cba00743f0807a80632f8c6ca867b206e2f8c07c871f006200e401dc50500f100c60098fc68057004c01e802b008a3ff400d940b012e00e2015c09100ce006ca05802b0cea044c23f803f15921e3c045402bab421774009c0f30056004c3ca8677005600c430687650c9a029ca0280748063295c015c02b006201a479d940b064e196c01d80610a1e431c2a28b0f00da19346d992c91f7601048b9800b0d1645f4041974703c62072036c093005d01a60368030808301a4020403180fe002403a80310bde00ac2669171276a5d54a2285d5218e52742f280610d5100c633a847f001201d4018863f003e0b72018c5270cea11fc00480750056133427a8031003e1eda03fc0811b8100c633a847f003e021479d917122fe45f48b985c72a9a00c2015c009005e00ac0408cc2805700ac0d18b0f0126002403a807f0056068c0048075161e024c33a847f2ab6007c14340938162092430480cc805719346d9940b064e067452c9427013a024c01d8321279600ac05482b6812719346d99666809b18cc771404ba2fe3f1c21e91748023095400840439e76012c79d92b702b500460c3809b035d0016a0a8017000a50543ce8ac8800b505404981530c960044021801b000a01d411483d9005211ea021d40b01250046049941502a6192c3ce91d92816013419682fb0022010c293404da5c20132049d415002d0136c0585268087010c76280170f3a24640a982070099010e23f801f01490046156804300221c6c049409f826a0a8c7fe409b834605c42ee407b849201ecb1f4099a60219e2000c0010191025615087ee80d3058c0344093936e1edc0ab814680ff556ca34402199ba008430686ff03fe01d433b87650c9a029a010ccdd088601840ff8cdd00ea17bc30a85d50042020c2928529012601fc02395072d6d01fe03f80938bde0c1c9709747275a2e5c0778d2080ff50543cd85ef0c2a1754baa849f11d219dc71c93011caa01fc2fc82dd2cc60acc08586e48043068c0c44017802e02aa00ec01700410046008801c811f005c0514065802e019203fc01702dd01f600b810e80f3005c096405d80220172034c0111359018600b8d2c800f005c003405b802e4e4a027c0170959010e00889608083005c06540278022009a01bc017150100d600b84a08067192cbd3402f802e033a008c011002f12fc00b81190012005c0ec402b864e00ca012c4bf0af5000625f800101290016762827f0a4d00066f7809b1bde05ec0898def000212fca0a815f0279000601580050a32009425f802f17e62fa45ed8a7300025b9a017c02500562fcc0d580050a32566c28984bf1bde41448be91710aa604c45398beb09c2557a015cdef018500166f7817b0226010c25f80351bde0012012c1ad097e010c23b84791bde06ac0bd851d0a365f5cacd809b2fba034c4ba859d0b3e028407189cf02261ccc9bc8bf102fe33d42cc8c6e804302dc0de401d92c2189c00e401f80565054012801f152200640158495198a036c0108bdb005e2c2403f81030f8e4cc43e28883012a00dc09c8cd3186618ec05f8f571df2004c01c403797b62a4403f8b6d017a00dc66980cf182230ca01bcb6d0f3600dc66386c1099209746658fb11c8e32aa01bc0bd029615a4aec81f106fe1fa4665402fa81600fc030402b805600bc049806c8057007c012803717b62a44666802b00f230ca01bc79d281e009401b804115022d3462394bd028a30aa020c037004a01045bf8a691316016a020c037004a010454e8117028a2a3a020c0370082009404a802f003202ec0da8b1900d201fc0098ee8808300945398b3917de06d45d1403780fa00dc8ec8b1e806f00bc1a68019006e31340278c4a806f009400c802f069a02548ec8d13170a2a8c00980bb1f7100be017801f004a00dc5ed8a91199a30cc0208079961201fc0cf8cd300b71df41264041816200ba01bd58f005f00bca058037005e0064012805b150201045a6405b802645fc1d29570808300dc00c8013004a01045b284ac808300940204037806e0094017940b16322fbc54e807f0083025479d4037805e00dc5c1940b004a29a4122898b15724c5444e87c901b900de01b802f0f3a01e4012804114c62a840a28527151e13d42948117070e1334551805b09922a6a03cc037008206d405d8025012a08ec017879d00f2023c58e87832ba622743e494bb137a2bac10785b50192033c1669332811f01fc03ed1d917e901e60da80bb0476050407f8d13163a1f240c8889d19f216142648706808300945408add189612b43c1827a806f502c017c01f004a33345b68037005600bc3e4889d008223c47c44041803e146cad98cc6805f007c5b68025005e01dc6668a91003202f44de820f00f223c44eb93330286) (q (ReplayFast.packedGroup 5 0x594c001806f2391000e0048017000a000c37380108007004c00b8009000e000c7e38fd507563e3a001c01304de0b2c22880031f85005e009826f2ca601bc8e640158cbe0012009d36700123e8486a8451000900467e3845122f5002e0008016800f4adc00585dc800b00140088f4a800b001c00280130f9a001e0038077158e01ca003c00721b200548ce808323a645fc8e5829d09b63b4a003c013000a001c0148fd90032111c8e5401599ba004a005c00b03f5004e00080111e9645fc009801505460a5c8e7877122490056009917f000a000483180111e96066c0168015239e020c3b88c67224a471439780570d0d00562fe80510022319c72581328027418c0088f4b22fe066c86c829d002600548e78917012a1fe48d388270c0e1edc1918351069e1b841de8088802b00447a5829d20c6066c04191d31696089426c805500b24714ac291a6802743647a591250e960b0c0418b168023006c00880250bb9004600095a1001a45fcabe81ad010e003c5f9400dab42046a005c04700b500162ee8049011d000600080050026012a002c00100264dc49b380050052002c0008003122a4adc0068957248a49dc88490a500b2066c5a5400da6ce002c0008013054601bc138800b054601bc48a93671a2200ac00992b724fe000c32d88df0fee1ea400695b724850036001891500564d9c00992b724fe002c1518d1100de0034000865b059610f435f923e801b004c00685e11ffd003646f87f70f52369a005c0050002004c015812b00522e34009800100560014095802900160f749b38013009a3c82005c001002600ac095800500523dc448a877317e61b9c77d8f7523a5001600c8001002600140ee8153282a002c7f3818d122a01c4a0f808c8017000400281dd02a61e6c01580110131001600c8013000200ac0c68075122a000c038807d283e505401c89752c7900060158005001a00540158001003e11a430381d10f6e006448c801d00221444005401f800a17bc13c80150056192c00083b708fe1254014801f109e03a4010860d02ca0444070402180ba1dba002c02126ce001495b89150641008600a864b0ce619d43ce8795002611fc00f96e71ff900160158023000a0082011d3670056594c010c37f002a5ca401982351239007601b848f188d00560008c41002a11fc00084131746007c61087b3182e054c3cd867b002a11fc00f93ef0c9a35fc9aa40158002006401b84851881002e969800a801b055403a400b809e3cea002c013013e3ad2000c005003a0004005800d002a034c9a2859b090e4d9c018807480170074000802126ce00140099679084a1694097800b0046) (ReplayFast.packedGroup 3 0x16000409c802f0005000600080048007000c2ee40018002268a001c005000600a400c8449088a00247ea4003922a000c00281ff000e00247c7845120bd001e00480010022001c009826f0006006c0d681a503fe0034022800f015a009c4ae813b17e2018c00a93cb00323e7c23a8034801f00040098003000e006c0d6800f03ee1e82008c0130006003458b976f00c9001e0008003001a474400981ff20c227a43fa92ad04de006c0d6800f034a065458b800500ee010c3b4895d02762fcc0319123234a017c13e832506460b4c8b583752da2454c477861f2386084c271826d0d3e0d92001c01304de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34909 : (runProg 6 (evenMask 217) (s34909,get4 s34909 0) p34909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h92 h100 h102 h108 h110 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7006,(R u1 Z3 1)⟩,⟨(R Z722 u110 110),Z4508,(R Z7677 u92 92),(R Z722 u110 110)⟩,⟨Z1791,(R Z5297 u84 84),Z1791,Z1791⟩,⟨Z2656,Z6310,Z2656,Z2656⟩⟩,⟨⟨(R Z164 u36 36),Z3722,(R Z7133 u110 110),(R Z164 u36 36)⟩,⟨Z941,(R (R (R Z4789 u36 36) u86 86) u100 100),Z941,Z941⟩,⟨(R u38 Z2032 38),Z5507,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3984 u84 84),Z7282,(R Z377 u24 24)⟩,⟨Z1280,Z4991,Z1280,Z1280⟩,⟨(R u108 Z2218 108),(R (R Z5778 u36 36) u100 100),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u92 92),Z6733,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4210 u84 84),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z531 15)⟩,⟨Z1502,(R (R Z5154 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2454,Z6098,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6873,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7031 u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),(R (R Z4584 u36 36) u100 100),(R Z7730 u118 118),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3763,(R Z7167 u110 110),(R u1 Z212 1)⟩,⟨Z986,(R (R Z4866 u36 36) u100 100),Z986,Z986⟩,⟨(R (R Z2079 u100 100) u102 102),Z5637,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2977,(R Z6596 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z406,Z4030,(R (R (R Z7316 u24 24) u88 88) u110 110),Z406⟩,⟨(R (R u90 Z1340 90) u92 92),Z5033,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5848,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3175,(R Z6762 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z593,(R Z4268 u86 86),(R (R Z7532 u24 24) u88 88),Z593⟩,⟨(R u90 Z1538 90),(R (R Z5197 u84 84) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2528 113),Z6147,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,(R (R Z6903 u24 24) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7058,(R u65 Z63 65)⟩,⟨(R u15 Z765 15),Z4676,(R Z7791 u110 110),(R u15 Z765 15)⟩,⟨(R u38 Z1936 38),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2815 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z265 38),Z3831,(R Z7198 u110 110),(R u38 Z265 38)⟩,⟨Z1084,Z4920,Z1084,Z1084⟩,⟨Z2121,Z5706,Z2121,Z2121⟩,⟨(R u90 Z3010 90),(R Z6648 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z455,Z4080,Z7396,Z455⟩,⟨Z1402,(R Z5068 u84 84),Z1402,Z1402⟩,⟨(R Z2344 u110 110),Z5968,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6798 u24 24) u88 88),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4332 u36 36) u100 100),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),(R Z5236 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z6196,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z6934 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z113,Z3677,(R (R Z7092 u24 24) u88 88),Z113⟩,⟨(R u49 (R u1 Z827 1) 49),Z4740,(R (R Z7828 u110 110) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z5415 u86 86),Z1990,Z1990⟩,⟨Z2880,(R Z6472 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R Z7235 u92 92),(R u79 Z328 79)⟩,⟨Z1171,(R Z4949 u86 86),Z1171,Z1171⟩,⟨Z2156,Z5752,Z2156,Z2156⟩,⟨Z3071,Z6713,Z3071,Z3071⟩⟩,⟨⟨Z496,Z4144,(R (R Z7484 u110 110) u118 118),Z496⟩,⟨Z1471,Z5126,Z1471,Z1471⟩,⟨(R u38 Z2362 38),(R Z6015 u110 110),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3252 127),Z6841,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4450,(R Z7644 u92 92),Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R Z6974 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7012 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),Z4538,(R (R Z7685 u92 92) u118 118),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R Z5306 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2671 u36 36),Z6346,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z172,Z3739,(R Z7143 u118 118),Z172⟩,⟨(R Z965 u84 84),(R Z4796 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2039,(R (R Z5598 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u49 Z2932 49),(R Z6562 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z383,Z3998,(R Z7290 u118 118),Z383⟩,⟨(R u90 Z1321 90),(R (R Z5002 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2241,(R (R Z5783 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4228 u84 84),(R (R Z7516 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1509,Z5174,Z1509,Z1509⟩,⟨Z2478,Z6111,Z2478,Z2478⟩,⟨(R u63 Z3273 63),(R Z6881 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7035,Z35⟩,⟨(R u79 Z751 79),Z4632,Z7742,(R u79 Z751 79)⟩,⟨Z1923,(R Z5352 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,(R Z7172 u118 118),(R u65 Z226 65)⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨Z2083,Z5651,Z2083,Z2083⟩,⟨(R Z2991 u26 26),Z6607,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R Z7333 u92 92),(R u1 Z415 1)⟩,⟨Z1366,Z5053,Z1366,Z1366⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5869,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3196,Z6769,Z3196,Z3196⟩⟩,⟨⟨(R u108 Z604 108),(R Z4284 u86 86),(R (R Z7538 u24 24) u88 88),(R u108 Z604 108)⟩,⟨(R Z1550 u86 86),(R (R Z5202 u84 84) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2532 113),(R Z6163 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6910,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7067,(R u65 Z67 65)⟩,⟨(R u79 Z785 79),Z4696,(R Z7801 u118 118),(R u79 Z785 79)⟩,⟨(R u38 Z1940 38),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3848,(R (R Z7204 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1094,(R Z4926 u84 84),Z1094,Z1094⟩,⟨Z2134,(R (R Z5711 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z6666 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,Z4104,(R (R Z7401 u24 24) u88 88),Z470⟩,⟨Z1412,(R Z5072 u84 84),Z1412,Z1412⟩,⟨(R u38 Z2350 38),(R (R Z5976 u24 24) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4352,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u79 Z659 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5243 u84 84),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),Z6207,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R (R Z6948 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7107 u92 92),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4758 u36 36) u100 100),(R Z7832 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,(R (R Z5454 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2884 u24 24),(R (R Z6487 u92 92) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7246 u118 118),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z4955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,(R (R Z5764 u36 36) u100 100),Z2172,Z2172⟩,⟨(R Z3092 u44 44),(R (R Z6717 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z500,Z4164,(R (R Z7494 u24 24) u88 88),Z500⟩,⟨Z1481,Z5136,Z1481,Z1481⟩,⟨(R u38 Z2366 38),Z6036,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3256 127),Z6848,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z697,Z4464,(R Z7649 u92 92),Z697⟩,⟨Z1758,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R Z6981 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7016,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R (R Z4564 u36 36) u100 100),(R Z7693 u110 110),(R u15 Z735 15)⟩,⟨Z1817,(R Z5312 u84 84),Z1817,Z1817⟩,⟨(R Z2695 u84 84),(R (R Z6358 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3747,Z7151,(R (R Z190 u84 84) u100 100)⟩,⟨Z972,(R (R Z4849 u36 36) u100 100),Z972,Z972⟩,⟨(R u38 Z2046 38),Z5606,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z394,Z4006,Z7296,Z394⟩,⟨(R u90 Z1331 90),Z5011,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2274 108),(R (R Z5787 u36 36) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3152 127),(R Z6744 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4242 u84 84),(R (R Z7521 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1516,Z5186,Z1516,Z1516⟩,⟨(R Z2504 u110 110),Z6119,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3293 127),Z6892,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7043,(R u1 Z39 1)⟩,⟨(R u79 Z757 79),Z4640,(R Z7755 u110 110),(R u79 Z757 79)⟩,⟨(R u38 Z1928 38),(R Z5362 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2761 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7178,(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),Z4906,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2104,Z5661,Z2104,Z2104⟩,⟨(R u90 Z2998 90),(R Z6623 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,Z7359,(R u65 Z437 65)⟩,⟨(R Z1388 u92 92),(R (R Z5057 u84 84) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,Z5915,Z2318,Z2318⟩,⟨Z3200,Z6778,Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4294 u86 86),(R (R Z7543 u24 24) u88 88),Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5206 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z6916,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R (R Z7083 u24 24) u88 88) u92 92),(R u65 Z71 65)⟩,⟨(R u79 Z789 79),Z4710,(R Z7814 u110 110),(R u79 Z789 79)⟩,⟨(R u38 Z1944 38),(R Z5394 u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),(R Z6436 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3860,(R (R Z7208 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1102 u24 24),(R Z4934 u84 84),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2142,(R (R Z5715 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6691 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4120,(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z483 u26 26)⟩,⟨(R Z1418 u26 26),(R Z5084 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2354,Z5992,Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R Z6819 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,Z4368,(R (R Z7565 u24 24) u88 88),Z676⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),(R Z6219 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3413,(R (R Z6952 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R (R Z7116 u92 92) u118 118),(R u65 Z129 65)⟩,⟨Z887,(R Z4771 u84 84),(R (R Z7849 u110 110) u118 118),Z887⟩,⟨Z2010,(R (R Z5469 u36 36) u100 100),Z2010,Z2010⟩,⟨(R Z2906 u118 118),Z6532,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3884,(R Z7255 u118 118),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z4979,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,(R (R Z5768 u36 36) u100 100),Z2182,Z2182⟩,⟨(R Z3097 u44 44),Z6723,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4180,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u90 Z505 90)⟩,⟨Z1492,Z5144,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6860,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4482,(R (R Z7658 u92 92) u118 118),Z708⟩,⟨(R Z1762 u100 100),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z6988 u110 110),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,Z7021,(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R (R Z4575 u36 36) u100 100),(R Z7710 u118 118),(R u79 Z743 79)⟩,⟨(R u38 Z1879 38),(R Z5320 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6366 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7156 u118 118),(R u1 Z200 1)⟩,⟨Z979,(R (R Z4862 u36 36) u100 100),Z979,Z979⟩,⟨Z2066,(R (R Z5615 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4018,(R (R Z7309 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5017 u36 36) u100 100),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u108 Z2281 108),Z5824,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3163 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z568,(R Z4256 u86 86),(R (R (R Z7527 u24 24) u88 88) u110 110),Z568⟩,⟨Z1529,Z5191,Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6135,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6898,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7050,(R u1 Z43 1)⟩,⟨(R u15 Z761 15),Z4660,(R Z7765 u110 110),(R u15 Z761 15)⟩,⟨(R u38 Z1932 38),(R Z5369 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2769 38),(R (R Z6392 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u38 Z256 38),Z3826,(R (R Z7188 u24 24) u88 88),(R u38 Z256 38)⟩,⟨Z1075,(R (R Z4911 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2109,(R (R Z5670 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u90 Z3006 90),Z6631,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4064,Z7387,(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1393,Z1393⟩,⟨Z2340,Z5959,Z2340,Z2340⟩,⟨Z3216,(R (R Z6793 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),(R Z4310 u86 86),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5215 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6187 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3345,Z6929,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R (R Z7087 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u79 Z793 79),Z4720,Z7820,(R u79 Z793 79)⟩,⟨Z1977,(R Z5402 u86 86),Z1977,Z1977⟩,⟨Z2855,(R Z6456 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R (R (R Z7213 u24 24) u88 88) u118 118),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z4940 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z5737,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z6700 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4132,(R Z7423 u92 92),(R u90 Z488 90)⟩,⟨Z1464,Z5116,Z1464,Z1464⟩,⟨Z2358,Z6007,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z6828 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R (R Z4430 u36 36) u100 100),(R Z7637 u92 92),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6226 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3432,(R (R (R Z6957 u24 24) u88 88) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z147,Z3716,Z7121,Z147⟩,⟨Z917,(R Z4780 u84 84),Z917,Z917⟩,⟨Z2027,Z5490,Z2027,Z2027⟩,⟨(R Z2910 u88 88),Z6540,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z366,Z3976,(R Z7268 u110 110),Z366⟩,⟨(R u90 Z1267 90),Z4987,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2204,(R (R Z5772 u36 36) u100 100),Z2204,Z2204⟩,⟨Z3108,(R Z6729 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4192 u84 84) u86 86),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u15 Z517 15)⟩,⟨Z1496,(R (R Z5149 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6072,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6867 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,Z4496,(R (R Z7669 u92 92) u110 110),Z718⟩,⟨(R Z1786 u36 36),(R Z5288 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6287 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z6997 u110 110),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R Z7007 u118 118),(R u1 Z5 1)⟩,⟨(R Z723 u110 110),Z4512,(R (R Z7682 u92 92) u110 110),(R Z723 u110 110)⟩,⟨Z1808,(R Z5299 u84 84),Z1808,Z1808⟩,⟨Z2658,Z6311,Z2658,Z2658⟩⟩,⟨⟨(R Z165 u36 36),Z3733,Z7134,(R Z165 u36 36)⟩,⟨Z960,(R Z4791 u86 86),Z960,Z960⟩,⟨(R u38 Z2033 38),Z5508,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2927 49),(R Z6555 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3986 u86 86),(R Z7287 u110 110),(R Z378 u24 24)⟩,⟨Z1287,(R (R Z4992 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u108 Z2219 108),(R (R Z5779 u36 36) u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,(R (R Z6734 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4214 u36 36) u84 84) u100 100),(R (R Z7512 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1503,(R (R Z5155 u36 36) u100 100),Z1503,Z1503⟩,⟨(R Z2475 u44 44),Z6103,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6878 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7032 u110 110) u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),(R Z7732 u118 118),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z5345 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3764,(R (R Z7168 u110 110) u118 118),(R u1 Z213 1)⟩,⟨Z990,(R (R Z4867 u36 36) u100 100),Z990,Z990⟩,⟨(R Z2080 u102 102),Z5647,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2988 u26 26),Z6598,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,(R (R Z7317 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨(R u108 Z2291 108),Z5849,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3177,Z6763,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z595 108),(R Z4270 u86 86),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u108 Z595 108)⟩,⟨(R u90 Z1539 90),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2529 113),(R Z6155 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6907,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7062,(R u65 Z64 65)⟩,⟨(R u15 Z766 15),Z4680,(R (R Z7792 u110 110) u118 118),(R u15 Z766 15)⟩,⟨(R u38 Z1937 38),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2824 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3832,Z7199,(R u38 Z267 38)⟩,⟨Z1085,(R (R Z4921 u84 84) u86 86),Z1085,Z1085⟩,⟨Z2130,Z5707,Z2130,Z2130⟩,⟨Z3012,(R Z6659 u110 110),Z3012,Z3012⟩⟩,⟨⟨Z459,(R (R Z4082 u36 36) u100 100),(R (R Z7398 u24 24) u88 88),Z459⟩,⟨Z1403,(R Z5069 u84 84),Z1403,Z1403⟩,⟨(R Z2345 u110 110),Z5970,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z6799 u24 24) u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4340,(R (R Z7554 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1629,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z6199,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,Z6937,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R (R (R Z7093 u24 24) u88 88) u118 118),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4741 u36 36) u100 100),(R Z7829 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1996,(R Z5417 u86 86),Z1996,Z1996⟩,⟨(R Z2881 u24 24),(R (R Z6479 u92 92) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3876,(R (R Z7236 u92 92) u118 118),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R Z4950 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2164 108),(R (R Z5761 u36 36) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3080,Z6714,Z3080,Z3080⟩⟩,⟨⟨(R u90 Z497 90),Z4146,(R Z7486 u118 118),(R u90 Z497 90)⟩,⟨Z1478,(R (R Z5128 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u38 Z2363 38),Z6019,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3253 127),(R Z6844 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,Z4452,(R Z7645 u92 92),Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5266 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3454,(R Z6975 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7013,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z4548,(R Z7686 u92 92),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z5307 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,(R (R Z6350 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z178,Z3741,Z7144,Z178⟩,⟨(R Z966 u84 84),(R Z4797 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2040,Z5601,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z6563 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z386,Z4000,Z7291,Z386⟩,⟨(R u90 Z1322 90),Z5008,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2269 108),(R (R Z5784 u36 36) u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3137 63),Z6739,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4234 u84 84),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u79 Z550 79)⟩,⟨Z1510,Z5177,Z1510,Z1510⟩,⟨(R Z2479 u44 44),(R (R Z6114 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3274 63),(R Z6883 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7036 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z4634,(R Z7746 u118 118),(R u79 Z752 79)⟩,⟨(R u38 Z1925 38),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7173,(R u65 Z227 65)⟩,⟨Z1046,Z4899,Z1046,Z1046⟩,⟨Z2084,(R (R Z5653 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2992,(R Z6615 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z4040,(R (R Z7341 u92 92) u118 118),(R u1 Z424 1)⟩,⟨Z1381,Z5054,Z1381,Z1381⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨Z3197,(R Z6775 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u108 Z606 108),(R Z4288 u86 86),(R (R Z7539 u24 24) u88 88),(R u108 Z606 108)⟩,⟨Z1553,(R (R Z5203 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2533 113),(R Z6164 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,(R Z6913 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7068 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4700,(R Z7804 u110 110),(R u79 Z786 79)⟩,⟨(R u38 Z1941 38),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3849,(R (R Z7205 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1095,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1095,Z1095⟩,⟨Z2135,(R (R Z5712 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6667 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4106,(R (R Z7402 u24 24) u88 88),Z472⟩,⟨Z1413,(R Z5075 u86 86),Z1413,Z1413⟩,⟨Z2351,(R Z5983 u92 92),Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4356,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5245 u84 84),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),Z6211,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z6949 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7108 u92 92),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4761,(R Z7837 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2006,Z5462,Z2006,Z2006⟩,⟨(R Z2885 u24 24),Z6495,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7249,(R u79 Z341 79)⟩,⟨Z1181,(R (R Z4956 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u108 Z2176 108),(R (R Z5765 u36 36) u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3094 u44 44),(R Z6719 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z501 90),Z4168,(R (R Z7498 u24 24) u88 88),(R u90 Z501 90)⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨Z2367,Z6040,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z6852 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4468,(R (R Z7650 u92 92) u118 118),Z702⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6260,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7018 u110 110),(R u65 Z23 65)⟩,⟨(R u15 Z739 15),(R (R Z4568 u36 36) u100 100),(R Z7695 u118 118),(R u15 Z739 15)⟩,⟨Z1871,(R Z5315 u86 86),Z1871,Z1871⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6362 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3749,Z7152,(R (R Z191 u84 84) u100 100)⟩,⟨Z973,Z4855,Z973,Z973⟩,⟨Z2050,Z5607,Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z6571,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z397,(R (R Z4009 u36 36) u100 100),(R Z7305 u118 118),Z397⟩,⟨(R u90 Z1332 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2275 108),(R (R Z5788 u36 36) u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3153 127),(R Z6746 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4243 u84 84),(R (R Z7523 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1520,Z5188,Z1520,Z1520⟩,⟨(R u49 Z2509 49),(R Z6123 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z6893,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3604,Z7045,(R u1 Z40 1)⟩,⟨Z758,Z4648,Z7756,Z758⟩,⟨(R u38 Z1929 38),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2762,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7184 u110 110),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),Z4908,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2105,(R (R Z5665 u36 36) u100 100),Z2105,Z2105⟩,⟨Z3002,(R Z6624 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u84 84),Z7361,(R u65 Z440 65)⟩,⟨(R Z1389 u92 92),(R Z5060 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,Z5951,Z2319,Z2319⟩,⟨Z3201,(R (R Z6779 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R Z4296 u86 86),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5207 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R (R Z6180 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,Z6917,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3647,(R (R Z7084 u24 24) u88 88),Z87⟩,⟨(R u79 Z790 79),Z4712,(R Z7815 u118 118),(R u79 Z790 79)⟩,⟨(R u38 Z1945 38),(R Z5399 u86 86),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2849 127),(R Z6444 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3861,(R (R Z7209 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R Z4935 u84 84),Z1129,Z1129⟩,⟨Z2143,(R (R Z5716 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R Z6694 u110 110) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4122 u84 84),(R (R Z7408 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1447,(R Z5086 u86 86),Z1447,Z1447⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨(R u63 Z3241 63),(R (R Z6825 u92 92) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z677,Z4422,(R (R (R Z7566 u24 24) u88 88) u118 118),Z677⟩,⟨Z1659,(R Z5251 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z6220 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,(R (R Z6953 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7117 u92 92),(R u65 Z130 65)⟩,⟨(R Z888 u26 26),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z7850 u110 110),(R Z888 u26 26)⟩,⟨Z2013,(R (R Z5470 u36 36) u100 100),Z2013,Z2013⟩,⟨(R (R Z2907 u88 88) u118 118),Z6535,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z349,Z3885,Z7256,Z349⟩,⟨(R u90 Z1262 90),Z4980,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2187 u110 110),(R (R Z5769 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3099,Z6724,Z3099,Z3099⟩⟩,⟨⟨Z507,Z4184,(R (R (R Z7503 u24 24) u88 88) u92 92),Z507⟩,⟨Z1493,Z5145,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6063,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6861 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z709,Z4484,(R (R Z7663 u92 92) u110 110),Z709⟩,⟨(R Z1763 u102 102),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6279 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z6990 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R Z7023 u110 110),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),(R (R Z4576 u36 36) u100 100),(R Z7714 u110 110),(R u79 Z744 79)⟩,⟨(R u38 Z1880 38),(R Z5323 u86 86),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2700,(R (R Z6367 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3760,Z7157,(R u1 Z201 1)⟩,⟨Z980,(R (R Z4863 u36 36) u100 100),Z980,Z980⟩,⟨Z2076,(R (R Z5616 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u113 Z2958 113),(R Z6587 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4020,(R (R Z7310 u24 24) u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5018 u36 36) u100 100),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u108 Z2284 108),Z5843,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3164 127),Z6754,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4262 u86 86),(R (R Z7528 u24 24) u88 88),Z579⟩,⟨(R u90 Z1532 90),Z5192,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R Z6899 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7051 u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),Z4664,(R Z7766 u118 118),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),(R Z5370 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2773 38),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z261,Z3827,(R Z7190 u92 92),Z261⟩,⟨Z1081,Z4917,Z1081,Z1081⟩,⟨Z2110,(R (R Z5671 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u90 Z3007 90),(R Z6639 u110 110),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4072,(R Z7392 u110 110),(R u65 Z449 65)⟩,⟨Z1399,(R Z5065 u84 84),Z1399,Z1399⟩,⟨Z2341,Z5963,Z2341,Z2341⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4320,(R (R Z7549 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6192,Z2541,Z2541⟩,⟨Z3351,(R Z6930 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R (R Z7088 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u79 Z794 79),Z4724,(R Z7821 u118 118),(R u79 Z794 79)⟩,⟨Z1978,(R Z5412 u86 86),Z1978,Z1978⟩,⟨Z2859,(R Z6459 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7214 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R Z4941 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,Z5748,Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z6703 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z489,Z4138,(R Z7424 u92 92),Z489⟩,⟨Z1468,(R (R Z5117 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u38 Z2359 38),Z6008,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3249 127),(R Z6835 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R (R Z4432 u36 36) u100 100),(R (R Z7639 u92 92) u110 110),Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6227 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,(R (R Z6958 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z149,Z3718,Z7122,Z149⟩,⟨Z922,(R Z4781 u84 84),Z922,Z922⟩,⟨Z2028,Z5491,Z2028,Z2028⟩,⟨(R (R Z2911 u88 88) u118 118),Z6542,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3978,(R Z7270 u118 118),(R Z374 u24 24)⟩,⟨(R u90 Z1268 90),Z4988,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),(R (R Z5773 u36 36) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z6730,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4196 u84 84),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u15 Z518 15)⟩,⟨Z1497,(R (R Z5150 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6087 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6868,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4498,(R (R Z7671 u92 92) u118 118),(R Z719 u110 110)⟩,⟨(R Z1787 u36 36),(R Z5294 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R Z6288 u118 118),Z2645,Z2645⟩,⟨Z3495,Z6998,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7009,(R u1 Z9 1)⟩,⟨(R u15 Z726 15),(R (R Z4516 u36 36) u100 100),(R (R (R Z7683 u92 92) u110 110) u118 118),(R u15 Z726 15)⟩,⟨Z1809,(R Z5302 u84 84),Z1809,Z1809⟩,⟨Z2665,(R Z6343 u118 118),Z2665,Z2665⟩⟩,⟨⟨(R Z166 u36 36),Z3735,(R Z7135 u118 118),(R Z166 u36 36)⟩,⟨Z961,(R Z4792 u86 86),Z961,Z961⟩,⟨(R u38 Z2034 38),Z5587,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2929 49),Z6558,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z379 u24 24),(R Z3988 u86 86),(R (R Z7288 u110 110) u118 118),(R Z379 u24 24)⟩,⟨(R u90 Z1319 90),Z4998,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2223 108),(R (R Z5781 u36 36) u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3125 63),Z6735,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z7513 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1504,(R (R Z5156 u36 36) u100 100),Z1504,Z1504⟩,⟨(R Z2476 u44 44),Z6107,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3271 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7033 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),Z4624,Z7733,(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z5348 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7170 u118 118),(R u65 Z221 65)⟩,⟨(R Z995 u24 24),Z4876,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2081 u100 100),Z5648,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4034,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u1 Z411 1)⟩,⟨Z1343,Z5051,Z1343,Z1343⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5865,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3194,(R (R Z6765 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4274 u36 36) u86 86) u100 100),(R (R Z7536 u24 24) u88 88),(R u108 Z600 108)⟩,⟨Z1542,(R (R Z5200 u84 84) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6159,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6908,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7064 u110 110),(R u65 Z65 65)⟩,⟨(R u15 Z767 15),Z4684,(R Z7794 u118 118),(R u15 Z767 15)⟩,⟨(R u38 Z1938 38),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2826 63),(R (R Z6400 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z3842,(R (R Z7202 u24 24) u88 88),Z275⟩,⟨Z1086,(R Z4924 u84 84),Z1086,Z1086⟩,⟨Z2131,(R (R Z5709 u36 36) u100 100),Z2131,Z2131⟩,⟨Z3018,(R Z6660 u110 110),Z3018,Z3018⟩⟩,⟨⟨Z460,(R (R Z4084 u36 36) u100 100),(R (R (R Z7399 u24 24) u88 88) u92 92),Z460⟩,⟨Z1404,(R Z5070 u84 84),Z1404,Z1404⟩,⟨Z2347,(R (R Z5974 u24 24) u88 88),Z2347,Z2347⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z6800 u24 24) u88 88),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4344,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R Z5240 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),Z6200,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z6943,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R (R Z7094 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4751 u84 84),(R Z7830 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5432,Z2001,Z2001⟩,⟨(R Z2882 u24 24),(R Z6482 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R Z7237 u92 92),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z4951 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2165 108),(R (R Z5762 u36 36) u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3082,Z6715,Z3082,Z3082⟩⟩,⟨⟨Z498,(R (R Z4152 u36 36) u100 100),(R (R (R Z7489 u24 24) u88 88) u92 92),Z498⟩,⟨Z1479,Z5131,Z1479,Z1479⟩,⟨Z2364,(R Z6022 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6846 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,Z4454,(R Z7646 u92 92),Z695⟩,⟨Z1712,(R Z5267 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2607 49),(R Z6248 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R Z6979 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R Z7014 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R Z4560 u36 36) u100 100),(R (R Z7687 u92 92) u118 118),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z5309 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2684,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2684,Z2684⟩⟩,⟨⟨(R Z188 u84 84),Z3742,(R Z7148 u110 110),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R (R Z4803 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2044 38),Z5604,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2943 113),(R Z6564 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,Z4002,(R Z7292 u118 118),Z390⟩,⟨(R u90 Z1323 90),Z5009,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2271 108),(R (R Z5785 u36 36) u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3140 63),Z6740,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4238 u84 84),(R (R Z7519 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1514,Z5182,Z1514,Z1514⟩,⟨(R u108 Z2497 108),(R (R Z6115 u24 24) u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3291 127),Z6884,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7037,(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z4636,(R Z7750 u110 110),(R u79 Z753 79)⟩,⟨(R u38 Z1926 38),(R Z5356 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2750 u118 118),(R (R Z6380 u24 24) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R (R Z7174 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1048,(R Z4904 u84 84),Z1048,Z1048⟩,⟨Z2087,Z5656,Z2087,Z2087⟩,⟨(R u90 Z2995 90),(R Z6616 u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4044,(R Z7342 u92 92),(R u1 Z426 1)⟩,⟨Z1382,Z5055,Z1382,Z1382⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨Z3198,Z6776,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z609 108),(R Z4290 u86 86),(R (R Z7540 u24 24) u88 88),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5204 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6168,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z6914,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7071,(R u65 Z69 65)⟩,⟨(R u79 Z787 79),Z4704,(R Z7806 u118 118),(R u79 Z787 79)⟩,⟨(R u38 Z1942 38),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),Z6423,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3854,(R (R Z7206 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1096,(R Z4930 u84 84),Z1096,Z1096⟩,⟨Z2136,(R (R Z5713 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u63 Z3035 63),(R Z6668 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4112,(R (R Z7403 u24 24) u88 88),(R Z480 u26 26)⟩,⟨Z1414,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1414,Z1414⟩,⟨Z2352,Z5988,Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z4360,(R (R (R Z7563 u24 24) u88 88) u110 110),Z669⟩,⟨(R Z1655 u92 92),(R Z5246 u84 84),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2550 49),Z6212,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R (R Z6950 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7112 u92 92),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4766,(R (R Z7838 u110 110) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2007,(R (R Z5465 u36 36) u100 100),Z2007,Z2007⟩,⟨Z2891,(R Z6520 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7251,(R u79 Z343 79)⟩,⟨Z1235,Z4964,Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R (R Z5766 u36 36) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3095 u44 44),Z6720,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4172,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u90 Z502 90)⟩,⟨Z1490,(R (R Z5138 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u38 Z2368 38),(R (R Z6046 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3258 127),(R Z6854 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z703,Z4470,(R Z7651 u92 92),Z703⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6264,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,Z6984,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7019,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R (R Z4572 u36 36) u100 100),(R Z7703 u118 118),(R u15 Z741 15)⟩,⟨(R u38 Z1873 38),(R Z5316 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6363 u24 24) u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3756,(R Z7154 u110 110),(R (R Z192 u84 84) u100 100)⟩,⟨Z974,(R (R Z4860 u36 36) u100 100),Z974,Z974⟩,⟨Z2064,(R (R Z5610 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u113 Z2953 113),Z6575,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4010 u36 36) u100 100),(R (R Z7307 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1333 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2278 108),Z5819,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3154 127),Z6747,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z565,(R Z4250 u84 84),(R (R Z7524 u24 24) u88 88),Z565⟩,⟨(R Z1522 u26 26),Z5189,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2511 49),Z6125,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),Z6894,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7047,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),Z4652,(R Z7763 u110 110),(R u15 Z759 15)⟩,⟨(R u38 Z1930 38),(R Z5365 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2767 38),(R (R Z6390 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7186 u118 118),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),Z4909,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R (R Z5668 u36 36) u100 100),Z2107,Z2107⟩,⟨Z3003,Z6626,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),(R Z4058 u86 86),(R Z7373 u110 110),(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),(R Z5061 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2338,Z5956,Z2338,Z2338⟩,⟨Z3203,(R Z6789 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),(R Z4304 u86 86),(R (R Z7545 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z6184,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,(R (R Z6918 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R Z7085 u24 24) u88 88),Z88⟩,⟨(R u79 Z791 79),Z4716,(R Z7817 u118 118),(R u79 Z791 79)⟩,⟨(R u38 Z1946 38),(R Z5400 u86 86),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3863,(R (R (R Z7211 u24 24) u88 88) u110 110),Z300⟩,⟨Z1141,(R Z4936 u84 84),Z1141,Z1141⟩,⟨Z2144,Z5734,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z6695 u110 110) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4126 u86 86),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z485 u26 26)⟩,⟨Z1452,(R Z5087 u86 86),Z1452,Z1452⟩,⟨(R u38 Z2356 38),Z5996,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3244 63),(R Z6826 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z682,Z4424,(R Z7633 u92 92),Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2571 113),Z6222,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3418,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3704,Z7119,Z139⟩,⟨(R Z889 u26 26),(R Z4776 u84 84),(R (R Z7851 u110 110) u118 118),(R Z889 u26 26)⟩,⟨Z2024,(R (R Z5471 u36 36) u100 100),Z2024,Z2024⟩,⟨(R (R Z2908 u88 88) u118 118),Z6536,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z353,Z3886,Z7257,Z353⟩,⟨(R u90 Z1264 90),(R (R Z4981 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,(R (R Z5770 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R Z6727 u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z512,Z4188,(R (R (R Z7504 u24 24) u88 88) u92 92),Z512⟩,⟨Z1494,Z5146,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6064,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6862,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z711,Z4488,(R (R Z7665 u92 92) u118 118),Z711⟩,⟨Z1765,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6280 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z6993,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,Z7024,(R u65 Z28 65)⟩,⟨(R u79 Z745 79),(R (R Z4578 u36 36) u100 100),(R Z7721 u118 118),(R u79 Z745 79)⟩,⟨Z1897,(R Z5326 u86 86),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R Z7159 u110 110),(R u1 Z206 1)⟩,⟨Z984,(R (R Z4864 u36 36) u100 100),Z984,Z984⟩,⟨(R (R Z2077 u100 100) u102 102),Z5634,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2965,Z6591,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),Z4024,(R (R Z7312 u24 24) u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5019 u36 36) u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u108 Z2287 108),Z5846,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3165 127),Z6756,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4264 u86 86),(R (R (R Z7529 u24 24) u88 88) u118 118),(R Z588 u44 44)⟩,⟨(R u90 Z1533 90),(R (R Z5195 u84 84) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6900,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7052,(R u1 Z45 1)⟩,⟨(R u15 Z763 15),Z4668,Z7767,(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),(R Z5371 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2806,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u38 Z262 38),Z3829,Z7193,(R u38 Z262 38)⟩,⟨Z1082,Z4918,Z1082,Z1082⟩,⟨Z2115,Z5697,Z2115,Z2115⟩,⟨Z3008,Z6643,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),Z4074,(R (R Z7393 u110 110) u118 118),(R u65 Z450 65)⟩,⟨Z1400,(R Z5066 u84 84),Z1400,Z1400⟩,⟨(R Z2342 u110 110),Z5964,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3225 u118 118),(R (R Z6795 u24 24) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4324,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u79 Z646 79)⟩,⟨Z1606,(R Z5221 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2542 49),Z6194,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z6932 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R (R Z7089 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z810,Z4732,Z7822,Z810⟩,⟨Z1983,(R Z5413 u86 86),Z1983,Z1983⟩,⟨Z2860,(R Z6460 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),Z3873,(R Z7227 u92 92),(R u15 Z317 15)⟩,⟨Z1167,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2154,Z5750,Z2154,Z2154⟩,⟨(R u127 Z3063 127),(R Z6710 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4140,(R (R Z7432 u92 92) u118 118),(R u90 Z491 90)⟩,⟨Z1469,Z5124,Z1469,Z1469⟩,⟨Z2360,(R Z6013 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R Z6837 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4440,(R (R Z7641 u92 92) u118 118),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5261 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u118 118),(R Z6228 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3437,(R Z6971 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z153,Z3719,(R Z7124 u110 110),Z153⟩,⟨Z936,(R Z4783 u84 84),Z936,Z936⟩,⟨Z2029,Z5492,Z2029,Z2029⟩,⟨Z2912,Z6543,Z2912,Z2912⟩⟩,⟨⟨Z375,Z3980,(R Z7274 u110 110),Z375⟩,⟨(R u90 Z1271 90),Z4989,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2214 u44 44),(R (R Z5775 u36 36) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),Z6731,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4202 u84 84),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z519 15)⟩,⟨Z1499,(R (R Z5152 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6870 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4502,(R Z7672 u92 92),(R Z720 u110 110)⟩,⟨(R Z1788 u36 36),(R Z5295 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3496,(R Z6999 u118 118),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,Z7010,(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4528,(R (R Z7684 u92 92) u110 110),(R u15 Z727 15)⟩,⟨Z1811,(R Z5303 u84 84),Z1811,Z1811⟩,⟨(R Z2670 u36 36),(R Z6344 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z167 u36 36),Z3738,(R Z7141 u110 110),(R Z167 u36 36)⟩,⟨(R Z964 u84 84),(R Z4795 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2038,Z5597,Z2038,Z2038⟩,⟨(R u49 Z2930 49),Z6559,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z380,Z3992,(R Z7289 u110 110),Z380⟩,⟨(R u90 Z1320 90),Z4999,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2224 108),(R (R Z5782 u36 36) u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),(R Z6736 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4226 u84 84),(R (R Z7515 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1508,Z5173,Z1508,Z1508⟩,⟨(R Z2477 u44 44),Z6108,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z6880 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7034 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z750 79),Z4628,Z7741,(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R Z5350 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,Z7171,(R u65 Z225 65)⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),Z5650,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),Z6604,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4036,(R (R Z7319 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1364,Z5052,Z1364,Z1364⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5868,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3195,(R Z6767 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z602,(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R (R Z7537 u24 24) u88 88) u118 118),Z602⟩,⟨(R u90 Z1545 90),(R (R Z5201 u84 84) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2531 113),(R Z6162 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7065,(R u65 Z66 65)⟩,⟨(R u15 Z768 15),Z4692,(R Z7799 u110 110),(R u15 Z768 15)⟩,⟨(R u38 Z1939 38),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2834 127),Z6408,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3847,(R (R (R Z7203 u24 24) u88 88) u92 92),Z284⟩,⟨Z1093,(R Z4925 u84 84),Z1093,Z1093⟩,⟨Z2133,(R (R Z5710 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z6663,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z463,Z4096,(R (R Z7400 u24 24) u88 88),Z463⟩,⟨Z1411,(R Z5071 u84 84),Z1411,Z1411⟩,⟨Z2349,(R (R Z5975 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,(R (R Z7556 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z5241 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),Z6203,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7103 u110 110),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4757,Z7831,(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,Z5441,Z2002,Z2002⟩,⟨(R Z2883 u24 24),(R Z6483 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7240,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z4953,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2166 108),(R (R Z5763 u36 36) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3086,Z6716,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z499 90),Z4160,(R (R Z7491 u24 24) u88 88),(R u90 Z499 90)⟩,⟨Z1480,Z5135,Z1480,Z1480⟩,⟨(R u38 Z2365 38),(R Z6023 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3255 127),Z6847,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z696,Z4456,(R (R Z7648 u92 92) u110 110),Z696⟩,⟨(R Z1736 u36 36),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z6980 u92 92) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7015,(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R Z4562 u36 36) u100 100),Z7689,(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5311 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2694 u100 100),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),Z3745,(R Z7150 u118 118),(R Z189 u100 100)⟩,⟨Z969,(R (R Z4839 u36 36) u100 100),Z969,Z969⟩,⟨(R u38 Z2045 38),Z5605,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z392,Z4004,(R (R Z7293 u24 24) u88 88),Z392⟩,⟨(R u90 Z1324 90),Z5010,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2272 108),(R (R Z5786 u36 36) u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3151 127),Z6741,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4240 u84 84),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1515,Z5183,Z1515,Z1515⟩,⟨(R u108 Z2498 108),(R (R Z6116 u24 24) u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3292 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7039 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z754 79),Z4638,(R Z7752 u118 118),(R u79 Z754 79)⟩,⟨(R u38 Z1927 38),(R Z5361 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2756 38),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7176 u92 92),(R u65 Z233 65)⟩,⟨Z1063,(R Z4905 u86 86),Z1063,Z1063⟩,⟨Z2095,Z5660,Z2095,Z2095⟩,⟨Z2997,Z6619,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7356,(R u65 Z434 65)⟩,⟨Z1387,Z5056,Z1387,Z1387⟩,⟨Z2315,Z5872,Z2315,Z2315⟩,⟨Z3199,(R Z6777 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z612 u92 92),(R Z4292 u86 86),(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5205 u84 84) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6172,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z6915 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7078 u110 110),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z4708,(R (R Z7813 u110 110) u118 118),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),(R Z5393 u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),(R Z6435 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3858,(R (R Z7207 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1100 u24 24),(R Z4933 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2141,(R (R Z5714 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6672,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4116,(R (R Z7404 u24 24) u88 88),(R Z482 u26 26)⟩,⟨(R Z1415 u26 26),(R Z5081 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u38 Z2353 38),Z5991,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R Z6814 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4364,(R (R (R Z7564 u24 24) u88 88) u118 118),Z671⟩,⟨(R Z1656 u88 88),(R Z5247 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6218 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z6951 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R (R Z7114 u92 92) u110 110),(R u65 Z128 65)⟩,⟨Z864,(R (R Z4768 u84 84) u86 86),Z7841,Z864⟩,⟨Z2009,(R (R Z5466 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2902,(R Z6528 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z344 79),Z3883,Z7254,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z4965,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2178 108),(R (R Z5767 u36 36) u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),Z6721,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4176,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u90 Z504 90)⟩,⟨Z1491,Z5141,Z1491,Z1491⟩,⟨Z2371,(R (R Z6047 u24 24) u88 88),Z2371,Z2371⟩,⟨(R u127 Z3259 127),(R Z6859 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z705,(R (R Z4476 u36 36) u100 100),(R (R Z7656 u92 92) u110 110),Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),Z6268,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,Z6985,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z7020 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R (R Z4573 u36 36) u100 100),(R Z7708 u110 110),(R u79 Z742 79)⟩,⟨(R u38 Z1874 38),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6364 u24 24) u88 88),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3758,Z7155,(R (R Z193 u84 84) u100 100)⟩,⟨Z978,(R (R Z4861 u36 36) u100 100),Z978,Z978⟩,⟨Z2065,(R (R Z5613 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z401,(R (R Z4012 u36 36) u100 100),(R (R (R Z7308 u24 24) u88 88) u92 92),Z401⟩,⟨(R u90 Z1334 90),(R (R Z5016 u36 36) u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2280 108),Z5820,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3162 127),Z6749,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,(R Z4252 u84 84),(R (R Z7525 u24 24) u88 88),Z567⟩,⟨(R u90 Z1527 90),Z5190,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6897 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7049 u110 110),(R u1 Z42 1)⟩,⟨(R u15 Z760 15),Z4656,(R (R Z7764 u110 110) u118 118),(R u15 Z760 15)⟩,⟨(R u38 Z1931 38),(R Z5366 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2768,(R (R Z6391 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z247,Z3823,Z7187,Z247⟩,⟨(R Z1074 u86 86),Z4910,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R (R Z5669 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u90 Z3004 90),Z6628,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4060 u86 86),(R Z7379 u110 110),(R u65 Z446 65)⟩,⟨(R Z1392 u92 92),(R Z5062 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2339,Z5957,Z2339,Z2339⟩,⟨Z3210,(R Z6791 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z632 15),(R Z4306 u86 86),(R (R Z7546 u24 24) u88 88),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2539 113),(R Z6186 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3341,(R Z6928 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R Z7086 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z792 79),Z4718,(R Z7819 u110 110),(R u79 Z792 79)⟩,⟨(R u38 Z1947 38),(R Z5401 u86 86),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u127 Z2852 127),(R Z6455 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R (R Z7212 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1151 u24 24),(R Z4939 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z6696 u110 110) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z486,(R Z4128 u86 86),(R (R Z7410 u24 24) u88 88),Z486⟩,⟨Z1456,Z5101,Z1456,Z1456⟩,⟨(R u38 Z2357 38),Z5998,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3247 63),(R (R Z6827 u92 92) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4428,(R Z7635 u92 92),Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6223,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R (R Z6956 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z7120,Z141⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4777 u84 84),(R Z7852 u118 118),(R (R Z913 u84 84) u86 86)⟩,⟨Z2025,Z5481,Z2025,Z2025⟩,⟨(R (R Z2909 u88 88) u118 118),Z6539,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z357,(R (R Z3934 u36 36) u100 100),(R Z7263 u118 118),Z357⟩,⟨(R u90 Z1265 90),Z4984,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2203,(R (R Z5771 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u108 Z3105 108),Z6728,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4190 u84 84) u86 86),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u15 Z513 15)⟩,⟨Z1495,Z5147,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6068,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z6865 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z714,Z4492,(R Z7667 u92 92),Z714⟩,⟨Z1785,(R Z5285 u84 84),Z1785,Z1785⟩,⟨(R u113 Z2635 113),Z6283,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z6994,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3561,(R Z7025 u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z746 79),(R (R Z4580 u36 36) u100 100),(R (R Z7728 u110 110) u118 118),(R u79 Z746 79)⟩,⟨Z1911,(R Z5341 u86 86),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3762,Z7160,(R u1 Z211 1)⟩,⟨Z985,(R (R Z4865 u36 36) u100 100),Z985,Z985⟩,⟨(R (R Z2078 u100 100) u102 102),Z5636,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2968,(R Z6595 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R Z405 u88 88),Z4028,(R (R Z7313 u24 24) u88 88),(R Z405 u88 88)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z5020 u36 36) u100 100),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5847,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3166 127),(R Z6760 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4266 u86 86),(R (R Z7530 u24 24) u88 88),(R Z590 u44 44)⟩,⟨Z1536,(R (R Z5196 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z6143,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z6901,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7054 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),Z4672,(R Z7772 u110 110),(R u15 Z764 15)⟩,⟨(R u38 Z1935 38),(R Z5372 u86 86),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6396 u24 24) u88 88) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3830,Z7195,(R u38 Z263 38)⟩,⟨Z1083,Z4919,Z1083,Z1083⟩,⟨Z2116,Z5703,Z2116,Z2116⟩,⟨(R u90 Z3009 90),(R Z6647 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4076,(R Z7395 u118 118),(R u65 Z452 65)⟩,⟨Z1401,(R Z5067 u84 84),Z1401,Z1401⟩,⟨(R Z2343 u110 110),Z5967,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3226 u110 110),(R (R Z6796 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4330 u36 36) u100 100),(R (R Z7551 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R Z5235 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6195,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R (R (R Z7091 u24 24) u88 88) u110 110),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4733,(R Z7827 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z5414 u86 86),Z1989,Z1989⟩,⟨Z2871,(R Z6467 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7228 u92 92),(R u15 Z320 15)⟩,⟨Z1168,(R Z4948 u86 86),Z1168,Z1168⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨Z3068,(R Z6712 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z495 90),Z4142,(R Z7459 u118 118),(R u90 Z495 90)⟩,⟨Z1470,Z5125,Z1470,Z1470⟩,⟨Z2361,(R Z6014 u110 110),Z2361,Z2361⟩,⟨(R u127 Z3251 127),Z6840,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z692,Z4444,(R Z7642 u92 92),Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6230,Z2594,Z2594⟩,⟨Z3451,(R Z6972 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3721,(R Z7126 u118 118),Z158⟩,⟨Z940,(R Z4788 u86 86),Z940,Z940⟩,⟨Z2030,Z5493,Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z376 u24 24),(R Z3982 u84 84),(R Z7276 u118 118),(R Z376 u24 24)⟩,⟨Z1273,Z4990,Z1273,Z1273⟩,⟨(R u108 Z2217 108),(R (R Z5776 u36 36) u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),Z6732,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4206 u84 84),(R (R (R (R Z7510 u24 24) u88 88) u92 92) u118 118),(R u15 Z530 15)⟩,⟨Z1500,(R (R Z5153 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6872 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z721 u110 110),Z4504,(R (R Z7676 u92 92) u118 118),(R Z721 u110 110)⟩,⟨(R Z1789 u36 36),(R Z5296 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2652,(R (R Z6294 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3498,(R Z7005 u110 110),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34909 ok34909)
