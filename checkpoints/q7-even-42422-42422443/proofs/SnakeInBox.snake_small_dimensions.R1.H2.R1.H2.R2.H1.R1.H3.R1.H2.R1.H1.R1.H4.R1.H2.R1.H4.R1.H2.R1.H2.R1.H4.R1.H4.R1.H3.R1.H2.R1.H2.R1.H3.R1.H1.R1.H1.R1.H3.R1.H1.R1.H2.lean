import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056833) (lf 15570108452) (lf 57349)) (node (lf 1269911) (lf 878304192388087836) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 131951865233436) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1826896) (lf 16712016101) (lf 16712016101))) (node (node (lf 92919001325701) (lf 3162411) (lf 101166478721066) (lf 92919001325701)) (node (lf 31338833174537) (lf 1597524) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839494346) (lf 102266124582956) (lf 15839494346) (lf 15839494346)) (node (lf 16040943823) (lf 882780298318807048) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 3424599) (lf 134153975529546) (lf 1812111379)) (node (lf 96218744414351) (lf 1117024662070427760) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040023) (lf 138553095848026) (lf 2040023) (lf 2040023)) (node (lf 8121147447) (lf 1098953083654291464) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 3506559) (lf 945866977925791818) (lf 12416393367)) (node (lf 136901614297241) (lf 9298086833846011674640) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 1099000913752653832) (lf 1990885) (lf 1990885)) (node (lf 68727732084845) (lf 990873288056274964) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597575) (lf 3350935) (lf 1044936275599491108) (lf 1597575)) (node (lf 4362346521) (lf 837761900606865448) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 9298086840443081441308) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 122607895101496) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3326259) (lf 8560199070791429079082) (lf 5033517067)) (node (lf 1044936279962468488) (lf 878304194132918326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770998050958) (lf 9150449846254446313516) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 747672307484622856) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3539297) (lf 828760193340211250) (lf 1220629)) (node (lf 133603213631667) (lf 8043483056850111528976) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388745191309338) (lf 8855365002464456196160) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 66528440393833) (lf 81369229328396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107127827) (lf 878297594512916496) (lf 6107127827) (lf 6107127827)) (node (lf 67623924949019) (lf 7600815246673852039192) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852597349) (lf 1004410478975811604) (lf 7852597349) (lf 7852597349)) (node (lf 139105067049149) (lf 120956211920916) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 134148203872292) (lf 4630683653)) (node (lf 417827) (lf 878304193461829676) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 95668786282536) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 1099000917779185732) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997285959254020) (lf 3473729) (lf 12348686392) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 981891933633462330) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092909203) (lf 102266795671606) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 6936723444023752441864) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771907383428) (lf 3342701) (lf 1044936275599687736) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 7084324422609508073488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 9150666037728258162766) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130745) (lf 12616957964) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 1080953530431176720) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 136349643374616) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455)) (node (lf 9445872510601273245884) (lf 9002893894868871446548) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 120957419880486) (lf 11208417415)) (node (lf 100617059377319) (lf 107214061338670) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 7084387486198430908456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484269) (lf 120959097602128) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 3244363) (lf 111063828348996) (lf 11745222791)) (node (lf 11068532865973856010252) (lf 1080977173353726030) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 136352327729216) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 129751499767816) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905047) (lf 3449251) (lf 1098986069003124804) (lf 14429905047)) (node (lf 35737953558553) (lf 138548129792016) (lf 35737953558553) (lf 35737953558553)) (node (lf 8657805393) (lf 14965932095) (lf 8657805393) (lf 8657805393)) (node (lf 8389615675) (lf 990899676335603724) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 963877532842246168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557073053) (lf 7084306414808068325404) (lf 106115557073053) (lf 106115557073053)) (node (lf 66528037642281) (lf 105014769614890) (lf 66528037642281) (lf 66528037642281)) (node (lf 2023663) (lf 846767993437601828) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 90119) (lf 17249018097) (lf 846774590507466788) (lf 90119)) (node (lf 1237135) (lf 107212853379100) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 8043618171436002656284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803241) (lf 14967079004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342585993) (lf 3391789) (lf 111062083518506) (lf 11342585993)) (node (lf 57728185999397) (lf 14631329882) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 119858310889516) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 1044909887320064008) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3359067) (lf 15838576720) (lf 5570256915)) (node (lf 855780147877691534) (lf 6346364587667236257808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 7600923349557583544374) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 990866690986868744) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094446217) (lf 1335363) (lf 8707908153360427843666) (lf 101715094446217)) (node (lf 136901614182553) (lf 1116971880478834704) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990887) (lf 1826828) (lf 1990887) (lf 1990887)) (node (lf 68727329366109) (lf 747678907372978196) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1044938474622779428) (lf 1335443)) (node (lf 532513) (lf 963877533915988008) (lf 532513) (lf 532513)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3522871) (lf 103366038880306) (lf 13624369291)) (node (lf 58827026571307) (lf 963877534855512118) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965201) (lf 8855364991469339918380) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 846751500763168776) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190509573) (lf 3260771) (lf 8560235103986494619698) (lf 46731190509573)) (node (lf 1089973376620322978) (lf 92368640737296) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 981890277923520576) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122617) (lf 294924) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361547) (lf 13087408144) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 6715389545532692463640) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 122605479264276) (lf 7315693637) (lf 7315693637)) (node (lf 141304224653533) (lf 7231925398996240449556) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 1044956066809085988) (lf 13221666949)) (node (lf 55528357437477) (lf 107213927120940) (lf 55528357437477) (lf 55528357437477)) (node (lf 1908933) (lf 105564391079976) (lf 1908933) (lf 1908933)) (node (lf 16175177963) (lf 122609640030278) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973575) (lf 3178821) (lf 129754720993336) (lf 1140973575)) (node (lf 33538124898341) (lf 1135014320964337722) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771729391762) (lf 136351656640566) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 6567806576947399835656) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 3457393) (lf 9002956965054864048184) (lf 5838675991)) (node (lf 101717107859607) (lf 9150359758868735950864) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1135024762163740756) (lf 6241820701) (lf 6241820701)) (node (lf 16712114409) (lf 655372) (lf 16712114409) (lf 16712114409))) (node (node (lf 85837127537679366701088780) (lf 734172511369134104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 9150404799263056248856) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986798663) (lf 122610311200804) (lf 7986798663) (lf 7986798663)) (node (lf 1007727) (lf 7748542319452104507412) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271621) (lf 3178789) (lf 6789203551122010554406) (lf 13745036271621)) (node (lf 127005875314855) (lf 1135014320159031342) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772377291) (lf 9150449844055423057960) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 1004423677276291154) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3490127) (lf 127556503011396) (lf 1187857)) (node (lf 15839109290) (lf 117660831105108) (lf 15839109290) (lf 15839109290)) (node (lf 12544308438262509764628) (lf 119860592590926) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028083) (lf 7453313342881852227592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143619751945) (lf 3219847) (lf 990899676335702084) (lf 18143619751945)) (node (lf 66524279136281) (lf 7600923328666862616592) (lf 66524279136281) (lf 66524279136281)) (node (lf 193522637176864) (lf 122604673597448) (lf 193522637176864) (lf 193522637176864)) (node (lf 8255135803) (lf 1044946171204288524) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 1080971123154092056) (lf 270359) (lf 270359)) (node (lf 864795044787617948) (lf 6862963500321660567580) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13282196222757368004648) (lf 12819300408) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 1958079) (lf 11408850980) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1044932977064558628) (lf 1106053)) (node (lf 1826959) (lf 1134996726765027356) (lf 1826959) (lf 1826959)) (node (lf 106115557171361) (lf 8043645193033766928412) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 15839518828) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3440943) (lf 129753781469226) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 16107724912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 61028197556295) (lf 7084369473998944649260) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946257) (lf 81372987424776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 3293533) (lf 134154512400466) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 684626313834856464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 1116992771199762486) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130743) (lf 9002956938666584981512) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780617) (lf 138551552344099) (lf 10805780617) (lf 10805780617)) (node (lf 1116994424628641944) (lf 9298239956233342550032) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925315) (lf 122609640030220) (lf 1925315) (lf 1925315)) (node (lf 114852675792889672658288700) (lf 97866467393556) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3260685) (lf 990899676335603748) (lf 872488965)) (node (lf 10805780625) (lf 1080971124227833896) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 94569274638376) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1004418178241675324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 3391803) (lf 120958225186866) (lf 24740957888523)) (node (lf 90068884532266470469812234) (lf 1080971125167358006) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63227757764691) (lf 8855419034664868462636) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255348851) (lf 74772159692808) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981046450943836164) (lf 3211625) (lf 7748479288848530505784) (lf 10182981046450943836164)) (node (lf 1499191) (lf 7600815242275805528080) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 9298140903429819285568) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872496543863466164280) (lf 120952453365772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111123) (lf 864780748316999696) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393243) (lf 95667712540696) (lf 138001394393243) (lf 138001394393243)) (node (lf 6778560549) (lf 1099000914557960212) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527037) (lf 828743700665794580) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 93469628776486) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 1080958479508570156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15570862216) (lf 119858042454056) (lf 15570862216) (lf 15570862216)) (node (lf 139104396091621) (lf 134155384815686) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3293509) (lf 111063291478076) (lf 5301723143)) (node (lf 59927477723179) (lf 1080969474624847936) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 131953878499386) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 103363220307976) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 3178869) (lf 9003074058645175894072) (lf 10268893331)) (node (lf 135801968320663) (lf 102264245534736) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 1135039055815114836) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185273) (lf 15838576652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 878296495538143256) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 9298023787849274884120) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 860288695038050342) (lf 16577798375) (lf 16577798375)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740061023700435124228) (lf 3309861) (lf 8560136018197622521894) (lf 9740061023700435124228)) (node (lf 8486322024707362447522) (lf 13087752250) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 9298086847040151207976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1062972122370768988) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035389081661512712200) (lf 3162451) (lf 14764703814) (lf 10035389081661512712200)) (node (lf 1433647) (lf 138549404860500) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891398) (lf 14630469716) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 138555110105330) (lf 8560117987306438590472) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10330428896601853558792) (lf 3441021) (lf 8560235113882099269700) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 8855301925681393827856) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 1004406080123928584) (lf 876645) (lf 876645)) (node (lf 16980598971) (lf 990907372917112844) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 774708756574732316) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 9297933718055750565916) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16175145191) (lf 13154902084) (lf 16175145191) (lf 16175145191)) (node (lf 8658067569) (lf 12348489764) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 909828284765110308) (lf 1597573)) (node (lf 2214830097) (lf 878297596123529256) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151800) (lf 927827290783072284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960523) (lf 122607492530226) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 3162419) (lf 846770193803214890) (lf 2885804043)) (node (lf 128105521160329) (lf 16644595832) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783569098) (lf 7600896322462261133356) (lf 130856783569098) (lf 130856783569098)) (node (lf 13577380161132323242064) (lf 666607517010395144) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013756563) (lf 3440993) (lf 129757942218856) (lf 12013756563)) (node (lf 11289920815357227327522) (lf 85771570872336) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072694811) (lf 9150449853951027707962) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781943) (lf 9003056017858387312648) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 756694357259911184) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 6346436649659320827928) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 12819005460) (lf 1597603) (lf 1597603)) (node (lf 139105067245789) (lf 9932685332) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 129749620408356) (lf 1409392645)) (node (lf 1335331) (lf 13087637548) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 8043555127638289121320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722662957) (lf 1004418178778546244) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 103366441533496) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 927848738104918074) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 131953073193006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 1062924286098178056) (lf 8255332435) (lf 8255332435))) (node (node (lf 702645114753925252) (lf 3178861) (lf 882806687403638840) (lf 702645114753925252)) (node (lf 65424633258023) (lf 9297915697060171284496) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1117005965339295822) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 11408850956) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618171440365453450) (lf 107212048072720) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 113259898847256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 1826852) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131196) (lf 846758099175309332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 107763280150566) (lf 9597689991)) (node (lf 56628003282983) (lf 13087653934) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829174300683) (lf 7084369471799921393704) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091565) (lf 1004423676739420234) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 3227975) (lf 127555966140476) (lf 11745239183)) (node (lf 59926403915789) (lf 981897979403911246) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 12885590080) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306045013) (lf 9127460872) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159251) (lf 3342709) (lf 8560235109484052758588) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 117657408552976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 122605479125012) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056315) (lf 1098979471933243404) (lf 2056315) (lf 2056315))) (node (node (lf 121508719763613) (lf 878301993096364056) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 1116976278525345816) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108016365787996326) (lf 12819185706) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 2056439) (lf 9003056024455457079316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10268778631) (lf 3309863) (lf 1098969576328790054) (lf 10268778631)) (node (lf 1384489) (lf 13826023502) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 9150666016837537234984) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 74769206706184) (lf 16175194347) (lf 16175194347))) (node (node (lf 10738606222) (lf 3424597) (lf 13556645962) (lf 10738606222)) (node (lf 11142328850567594852390) (lf 1135024766928781398) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650899) (lf 131955757547606) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 3383707) (lf 9003056050843736145988) (lf 101715094462613)) (node (lf 106115288719513) (lf 7896134284241535614992) (lf 106115288719513) (lf 106115288719513)) (node (lf 942187) (lf 1004418174752014344) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 846758097832935444) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 13087506460) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 105563585773596) (lf 516151) (lf 516151)) (node (lf 15638257833) (lf 13557555274) (lf 15638257833) (lf 15638257833)) (node (lf 1056889) (lf 13556596772) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 15838576676) (lf 90117)) (node (lf 1269903) (lf 864780749122306076) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 136349911810076) (lf 1564847) (lf 1564847)) (node (lf 136904835899561) (lf 14094426194) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268778629) (lf 3244331) (lf 103365502009386) (lf 10268778629)) (node (lf 57728185999399) (lf 14362632278) (lf 57728185999399) (lf 57728185999399)) (node (lf 129757137682628) (lf 105564659515436) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943791) (lf 74771488407560) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3473751) (lf 14093533264) (lf 3422724115)) (node (lf 131403384971431) (lf 1135039058432458864) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761433) (lf 136355548954736) (lf 1761433) (lf 1761433)) (node (lf 7986896983) (lf 7748542312855034740744) (lf 7986896983) (lf 7986896983))) (node (node (lf 88520954912905) (lf 3539327) (lf 1098993765584617552) (lf 88520954912905)) (node (lf 106115288604825) (lf 963849490866536464) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876163) (lf 14965571596) (lf 1876163) (lf 1876163)) (node (lf 68727732019293) (lf 1098959680723779604) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204363) (lf 3178761) (lf 1098979471933243428) (lf 1204363)) (node (lf 270361) (lf 878304193193394216) (lf 270361) (lf 270361)) (node (lf 565315) (lf 981870486714220572) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1004413779926663224) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3359031) (lf 1062942977796210730) (lf 11476787339)) (node (lf 127555698237576) (lf 927841589735833654) (lf 127555698237576) (lf 127555698237576)) (node (lf 7583965263) (lf 9298023798844391161900) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 9127100424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46730922074131) (lf 3162467) (lf 7748461271151486107698) (lf 46730922074131)) (node (lf 133602945163411) (lf 8855139796094808195088) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 9150512907644345892928) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393785) (lf 945837291111350284) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107127819) (lf 9663963152) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665754) (lf 756688305919426584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 122605479182356) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 127553281785876) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 990907372917112868) (lf 4630814725)) (node (lf 1368227) (lf 864785697394393132) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 7600842277067709333544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 122609103093830) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997286160605188) (lf 3506497) (lf 115461069619256) (lf 9887652997286160605188)) (node (lf 8633913990596238000266) (lf 1080966176089964602) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361344659) (lf 105565330604086) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 85772108734596) (lf 3211631) (lf 1098979471933440056) (lf 85772108734596)) (node (lf 101717107957927) (lf 774698306382430224) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 9298239990318203011150) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283625) (lf 13153894412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 1080971122617221136) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 138548666662936) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 122609103093796) (lf 7449944167) (lf 7449944167)) (node (lf 1056891) (lf 945837291111759892) (lf 1056891) (lf 1056891)))) (node (node (node (lf 747680011046158471) (lf 3473695) (lf 127554489745446) (lf 747680011046158471)) (node (lf 96218610196615) (lf 963877534318641198) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537163) (lf 7600923341861002149928) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007368016167084) (lf 122610311200848) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706439) (lf 3293515) (lf 13153992772) (lf 13892706439)) (node (lf 130304812884139) (lf 1117005970372755534) (lf 130304812884139) (lf 130304812884139)) (node (lf 12544308438262509879364) (lf 138551351017536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724918087124272316500) (lf 134149546344456) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7896026202252887867526) (lf 3506553) (lf 909834882237677636) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 7084369458605781860368) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241787937) (lf 122604673400840) (lf 6241787937) (lf 6241787937)) (node (lf 8255332443) (lf 1062957271447273484) (lf 8255332443) (lf 8255332443))) (node (node (lf 990895282853224602) (lf 981874339165716504) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472877) (lf 756690504942682140) (lf 139101174472877) (lf 139101174472877)) (node (lf 13282196226605860044900) (lf 1062972119015325738) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 2023647) (lf 945847186716147748) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 17249018049) (lf 97861232902180) (lf 155655)) (node (lf 1564823) (lf 981874339434151964) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8855274910680699322396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145129) (lf 15570821224) (lf 16175145129) (lf 16175145129))) (node (node (lf 11342651529) (lf 3457325) (lf 11409162282) (lf 11342651529)) (node (lf 57727112224777) (lf 16107044899) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806795) (lf 131952938975276) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855513644349823500462) (lf 1062924286097981448) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3391835) (lf 16375513168) (lf 5570453523)) (node (lf 1071961176664260774) (lf 83572547584016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 864791189650931766) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 1044909887320621064) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876937) (lf 107214866432035) (lf 9003056058540317540434) (lf 10268876937)) (node (lf 864792845495894168) (lf 1134986279256752144) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892547) (lf 122608700391436) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 7748380189865518874644) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1098981670956531748) (lf 1597587)) (node (lf 10805813401) (lf 981877088682983464) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 9298140883638609985564) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 1062972119954849848) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3178809) (lf 107764085456946) (lf 13624500363)) (node (lf 58827831894059) (lf 981884785264377910) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271052884099088) (lf 981879282807242796) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663525096) (lf 882780298319003656) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10182728842672787832836) (lf 3309923) (lf 9002956961756329164850) (lf 10182728842672787832836)) (node (lf 1089971177395601554) (lf 6715371526736136437776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 1080969471202066496) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 101158828146700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 878301992559493136) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 7084324427007554584600) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 1004418175557320724) (lf 7315693605) (lf 7315693605)) (node (lf 141304224653501) (lf 7748434233061047418900) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 107762072748165) (lf 3408153) (lf 1098999263142838308) (lf 107762072748165)) (node (lf 10773096719422698307588) (lf 963877534184423468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613961) (lf 113260972589096) (lf 1613961) (lf 1613961)) (node (lf 132507057873069) (lf 122610311200838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3154255887) (lf 3195205) (lf 134152767569976) (lf 3154255887)) (node (lf 24741897609229) (lf 927847087293972544) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 138550679928886) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 8707628889501600137224) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3482023) (lf 8560280143281303289912) (lf 3691175955)) (node (lf 135802102669479) (lf 9297933711458680799248) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 1080983764853276756) (lf 8389369885) (lf 8389369885)) (node (lf 136905641238713) (lf 14093533196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280084) (lf 878287699444989976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 7600923333064909127704) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 129757338239012) (lf 7986798631) (lf 7986798631)) (node (lf 974959) (lf 8117477200926966628372) (lf 974959) (lf 974959)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 8560090982201348735014) (lf 22541666230281)) (node (lf 100617059360903) (lf 12215148598) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698504331) (lf 9298023796645367906344) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1062972121699680338) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3539279) (lf 129755526299716) (lf 44531361882121)) (node (lf 129754989961386) (lf 119852807913507) (lf 129754989961386) (lf 129754989961386)) (node (lf 1761367) (lf 131955220676686) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 828737103596027912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 3375485) (lf 1044942872669454404) (lf 31337759285257)) (node (lf 35737953443865) (lf 864770298930003984) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585337443753263136) (lf 860280996443275272) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 16980599027) (lf 120952453726220) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 1135014318682636312) (lf 221207) (lf 221207)) (node (lf 1135012671898730668) (lf 7084324429206577840156) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13282196226605860044840) (lf 14966784056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 9445859000902036996286) (lf 828755793682972708) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 846777889042399268) (lf 1138821)) (node (lf 8191210140627507527822) (lf 1135014318951071772) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 8855301932278463594524) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 16376127604) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812045835) (lf 3457327) (lf 134151828045866) (lf 1812045835)) (node (lf 101716168335497) (lf 16643981347) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758551566) (lf 819749695819005996) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722695761) (lf 7231790284410349322248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 3318163) (lf 127558113624156) (lf 14161191059)) (node (lf 1466419) (lf 9150269686876188377104) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1135007169977679926) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880279) (lf 8560280116893024223240) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416458905) (lf 878285499884830736) (lf 12416458905) (lf 12416458905)) (node (lf 9150449853405433495704) (lf 85772107743256) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925283) (lf 122610311200780) (lf 1925283) (lf 1925283)) (node (lf 114852675792889672121417788) (lf 101165002326036) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1044942872669356068) (lf 1409359877)) (node (lf 12953329817) (lf 1134999476013858856) (lf 12953329817) (lf 12953329817)) (node (lf 1459221260487139394) (lf 7084324435803647606824) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941613) (lf 122608700407876) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559941) (lf 3440955) (lf 127555295051826) (lf 15944059559941)) (node (lf 102816082665643) (lf 1135014320695902262) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026200147) (lf 9150666019036560490540) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 945830694041714696) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046451145187332) (lf 3228009) (lf 8117414170323392626744) (lf 10182981046451145187332)) (node (lf 31339772796967) (lf 756683907872915472) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9298239982621621616704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 11140382732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627467) (lf 927831143100301328) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 100065759117336) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 122606955348004) (lf 15906709733) (lf 15906709733)) (node (lf 139104664395965) (lf 7748461254658811691028) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3375389) (lf 97867675353126) (lf 4764852231)) (node (lf 10773348923200854310916) (lf 1135001675037114412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 131952670539816) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 111063492853834) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3342661) (lf 12617121852) (lf 5301985295)) (node (lf 59926403964941) (lf 1135012670153392192) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 136351925076026) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415253) (lf 107761266884616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268893319) (lf 3195253) (lf 882808886426894396) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 105562780467216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1135043453861691476) (lf 14832853149) (lf 14832853149)) (node (lf 17249018041) (lf 16375513100) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730843) (lf 878297595049787416) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 9150512885654113337368) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257831) (lf 1004410480183771174) (lf 15638257831) (lf 15638257831)) (node (lf 2105583) (lf 8560235087493820203028) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740061028098481635332) (lf 3326245) (lf 882796791798988838) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 12886237248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832722117) (lf 1080956277062533160) (lf 14832722117) (lf 14832722117)) (node (lf 7449927727) (lf 1099000919389798492) (lf 7449927727) (lf 7449927727))) (node (node (lf 87970662170760) (lf 3227987) (lf 15570108486) (lf 87970662170760)) (node (lf 61026049810471) (lf 138551552344148) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540278906820018198) (lf 16107044948) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 136355885498596) (lf 8560136001704948105224) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10330428900450345598984) (lf 3506557) (lf 9002956971651933814852) (lf 10330428900450345598984)) (node (lf 11511056563710617518104) (lf 9150449830861283524624) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 942181) (lf 1004410478170505224) (lf 942181) (lf 942181)) (node (lf 16846315739) (lf 1098993765584617484) (lf 16846315739) (lf 16846315739))) (node (node (lf 516111) (lf 878296495806578716) (lf 516111) (lf 516111)) (node (lf 1135012671898615964) (lf 95667980976156) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 132506789404841) (lf 14966882372) (lf 132506789404841) (lf 132506789404841)) (node (lf 1056893) (lf 12616957988) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 101160438923300) (lf 1138823)) (node (lf 4362346525) (lf 11275624488) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 7896134290838605381660) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255266891) (lf 1062972119552196658) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033287691) (lf 3227955) (lf 8707709972986590625834) (lf 5033287691)) (node (lf 101166412513416) (lf 16912769148) (lf 101166412513416) (lf 101166412513416)) (node (lf 122059683872910) (lf 9150422824656682041388) (lf 122059683872910) (lf 122059683872910)) (node (lf 13577380161132323209296) (lf 7748299118475156291592) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 3473761) (lf 134155988795496) (lf 14161240211)) (node (lf 11289920813158002606098) (lf 7084252365015470014480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696388745191374922) (lf 9298023806540972556346) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577650871) (lf 81366276538380) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 878294295977984016) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232307) (lf 92369177608216) (lf 67624059232307) (lf 67624059232307)) (node (lf 8929278100447367282850) (lf 14966489108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139105067245757) (lf 111060607123476) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 134148203790372) (lf 2483134469)) (node (lf 303139) (lf 819749701120606252) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 8855211866882985787432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 1004423676336767044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3375425) (lf 107764488110136) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 102265520816186) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 136351119769646) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 702645114753925252) (lf 3195245) (lf 7748515317645549535288) (lf 702645114753925252)) (node (lf 65424633159703) (lf 94567664025616) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 1135020364117213262) (lf 6241869909) (lf 6241869909)) (node (lf 136905775554745) (lf 945849385739436044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 963877532305375248) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 10201235480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 122607492284452) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345000124) (lf 7748515297854340235284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 11140644902) (lf 10134560903)) (node (lf 56628540137479) (lf 878301994572759086) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 7600878305864728363048) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 1099000918181838922) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892722831) (lf 3293511) (lf 129754989428796) (lf 13892722831)) (node (lf 59927477723149) (lf 981897981551394894) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 117660629778496) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300565) (lf 115457848393736) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429642899) (lf 3252619) (lf 8707854098070271393852) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 119856431841296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 14965792804) (lf 1827035) (lf 1827035)) (node (lf 8389615731) (lf 103359462211596) (lf 8389615731) (lf 8389615731))) (node (node (lf 121508719730837) (lf 878304192119652376) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 1134990677303263256) (lf 103916399599773) (lf 103916399599773)) (node (lf 1908841) (lf 14966669354) (lf 1908841) (lf 1908841)) (node (lf 2056431) (lf 11140382756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11342520455) (lf 3326247) (lf 9002956955159259398182) (lf 11342520455)) (node (lf 31338833174565) (lf 688163) (lf 31338833174565) (lf 31338833174565)) (node (lf 129757137682628) (lf 95669054717996) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194343) (lf 9126903816) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170760) (lf 3490133) (lf 120959835799626) (lf 87970662170760)) (node (lf 11142328850567594852366) (lf 1080983770423492698) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134423) (lf 136353804124246) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 909801896486158344) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893333) (lf 3408255) (lf 9003074065242245660740) (lf 10268893333)) (node (lf 136902151184567) (lf 8043708236831480463376) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 990866690986729480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846119099) (lf 882786895388770324) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 819744752848519196) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 113260167282716) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 14966931530) (lf 136905372803301) (lf 136905372803301)) (node (lf 8658034753) (lf 655396) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 16375513124) (lf 155653)) (node (lf 1564827) (lf 927831143905607708) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 138548935098396) (lf 1581121) (lf 1581121)) (node (lf 15638241449) (lf 14966997074) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3309867) (lf 107763548586026) (lf 11342520453)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839494340) (lf 113261241024556) (lf 15839494340) (lf 15839494340)) (node (lf 16040911055) (lf 909801896485683208) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3490135) (lf 14764703824) (lf 5570207763)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 131403384971407) (lf 131403384971407)) (node (lf 2039961) (lf 138554572243056) (lf 2039961) (lf 2039961)) (node (lf 7986896951) (lf 8117477194329896861704) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715631349909) (lf 92369916026920) (lf 1044956066809086032) (lf 101715631349909)) (node (lf 136902151184553) (lf 981863889644453904) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876131) (lf 105014769303564) (lf 1876131) (lf 1876131)) (node (lf 70926889558125) (lf 91269397528596) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3211529) (lf 103359462211620) (lf 1335435)) (node (lf 4362346513) (lf 927848736896958504) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 1080949679992766492) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 122607895183416) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3424567) (lf 9003001993354556440618) (lf 13624270987)) (node (lf 1400875) (lf 927848737836482614) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 927836086876094508) (lf 5436465169) (lf 5436465169)) (node (lf 132507124990184) (lf 801715503818375176) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190509587) (lf 3195235) (lf 8117396152626348228658) (lf 46731190509587)) (node (lf 133603213598867) (lf 9297861653864642740240) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 9298086860234290741312) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440295481) (lf 990873288056143884) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 10939924496) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 9150341748868272947224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1004413777510744084) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 129752305074196) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 1044950569250865188) (lf 10000343173)) (node (lf 1400995) (lf 927836092177694764) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 100066832859176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 12818448454) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 3522881) (lf 120958627840056) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1080971125435793466) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 12214501430) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 3285391) (lf 8117513249515194957880) (lf 1237015)) (node (lf 101717107957911) (lf 7895981161854204739600) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 9298276019115222040654) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018101) (lf 573452) (lf 17249018101) (lf 17249018101))) (node (node (lf 51131384569877) (lf 1134996725959720976) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 7084369463003828371480) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 14965932068) (lf 7047274567) (lf 7047274567)) (node (lf 1056887) (lf 990873288056553492) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122313) (lf 3490079) (lf 129753513033766) (lf 1122313)) (node (lf 127005338443943) (lf 981891932828155950) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772278987) (lf 864783493069537320) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 129757338239056) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3359055) (lf 115461874925636) (lf 13892968591)) (node (lf 12617883818) (lf 1135020366734786638) (lf 12617883818) (lf 12617883818)) (node (lf 12544200348022960848916) (lf 13825114190) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101522781798484) (lf 801715505831755784) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 3539321) (lf 9002920942854914785348) (lf 1253401)) (node (lf 31339772715033) (lf 819734302656217104) (lf 31339772715033) (lf 31339772715033)) (node (lf 193522637176912) (lf 1004384089891045384) (lf 193522637176912) (lf 193522637176912)) (node (lf 8255332411) (lf 1098986069003108364) (lf 8255332411) (lf 8255332411))) (node (node (lf 990895282651873428) (lf 981891931351760920) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472861) (lf 9297915703657241051164) (lf 139101174472861) (lf 139101174472861)) (node (lf 108807751488355205487820840) (lf 1099000916034355242) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 2023615) (lf 1044926379994693668) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 17248952513) (lf 945853783786012708) (lf 155659)) (node (lf 1826967) (lf 981891931620196380) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705601568) (lf 9150422815860589019164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016041) (lf 15571083368) (lf 16712016041) (lf 16712016041))) (node (node (lf 6198790635083801870468) (lf 3359023) (lf 120957688315946) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 16107462768) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806791) (lf 136350985551916) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 1098953083653816328) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3490139) (lf 120960372670546) (lf 10134659219)) (node (lf 1071961176664260750) (lf 6715299469142098378768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978131) (lf 9150449851752004452406) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130791) (lf 8117513223126915891208) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 13086916643) (lf 9003074085033454960744) (lf 12416393365)) (node (lf 1116998273120780456) (lf 9298140877041540218896) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892515) (lf 14965850124) (lf 1892515) (lf 1892515)) (node (lf 68727329235005) (lf 9002758786880050085908) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 107757508788260) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 981891932425502760) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1004410481660166204) (lf 16846250155) (lf 16846250155))) (node (node (lf 909820593553129611) (lf 3211577) (lf 11946033202) (lf 909820593553129611)) (node (lf 58827026554891) (lf 981891933365026870) (lf 58827026554891) (lf 58827026554891)) (node (lf 1728595) (lf 1080958476085788716) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 74771488604168) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187346) (lf 3342691) (lf 8560280139982768406578) (lf 10182981046451145187346)) (node (lf 1089973376418857106) (lf 6862945479326081286160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 1116998268757901376) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 107756703219724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698127515) (lf 837759150552727568) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 774702704428941336) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 1004423673115541524) (lf 7852564549) (lf 7852564549)) (node (lf 141304224522429) (lf 9002812830075578630164) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1062977062656868388) (lf 1006706695)) (node (lf 10773348923201055662114) (lf 981879287706239020) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15637979273) (lf 11274977320) (lf 15637979273) (lf 15637979273)) (node (lf 16980484331) (lf 129757338239046) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301739535) (lf 3227973) (lf 107764756545596) (lf 5301739535)) (node (lf 59926403964965) (lf 927848738507571264) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 105565599039546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 97865662087176) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 3506545) (lf 9003002001051137835064) (lf 5838659591)) (node (lf 100617327796375) (lf 95667175669776) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 1117012562409111636) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114361) (lf 14764703756) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280076) (lf 878294296514854936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 8855301930079440338968) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 134155384815652) (lf 6912794663) (lf 6912794663)) (node (lf 14093889000144529899582) (lf 945837291111841812) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 7231952430489609371686) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 13087719478) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 927833887852838952) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 1098993765584617535) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 3211601) (lf 134153572876356) (lf 10035389081661512728588)) (node (lf 129754989961386) (lf 119859854393428) (lf 129754989961386) (lf 129754989961386)) (node (lf 65426781003847) (lf 136353267253326) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 7748461248061741924360) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330320810210796666888) (lf 3391869) (lf 1098986069003206724) (lf 10330320810210796666888)) (node (lf 66524816023593) (lf 7896071233846752313360) (lf 66524816023593) (lf 66524816023593)) (node (lf 193522637078560) (lf 12818907144) (lf 193522637078560) (lf 193522637078560)) (node (lf 16980599019) (lf 127550328799244) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 756694358065217564) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 8043555121041219354652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860028456) (lf 12819333180) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 2105473) (lf 93463857414180) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 882806686598234148) (lf 1204357)) (node (lf 1318945) (lf 774711505823563816) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 9150449837458353291292) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315742795) (lf 1004403883919212594) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3506479) (lf 7231952432688632627242) (lf 2885787659)) (node (lf 128105521160359) (lf 16644333688) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758518798) (lf 7896026213243641315372) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 111225898279995991999184976) (lf 666607516339306504) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 3375457) (lf 129757136912476) (lf 12013723795)) (node (lf 63225878470707) (lf 9297843639466133225488) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694859) (lf 8855401025763917086774) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 9003001974662858768392) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393353) (lf 734172510832263184) (lf 12416393353) (lf 12416393353)) (node (lf 1116998273120665752) (lf 7084252369413516525592) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1990851) (lf 129757338238988) (lf 1990851) (lf 1990851)) (node (lf 114852675792886373586534460) (lf 103364025614356) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 1062957271447273508) (lf 2483101701)) (node (lf 12953329809) (lf 1135014319756378152) (lf 12953329809) (lf 12953329809)) (node (lf 1459212463387459588) (lf 7600833269868454576168) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68727060930667) (lf 1004413780731969604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957921293) (lf 3506491) (lf 129754318340146) (lf 24740957921293)) (node (lf 96218878664843) (lf 864793393975787578) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 105564793733166) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 990866690986508296) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 3309929) (lf 882806686732550200) (lf 86321931657363)) (node (lf 65424767508519) (lf 8855193839290336739344) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 981897974504915022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710125199416) (lf 828753594659684364) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111115) (lf 927848735286345744) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 102264782405656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 516132) (lf 16443580645) (lf 16443580645)) (node (lf 139104127525053) (lf 8117396136133673811988) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 101166210285606) (lf 4764917767)) (node (lf 1368103) (lf 1135014320024813612) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 136350717116456) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057823917) (lf 122609103142986) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 3162439) (lf 115461338054716) (lf 9731956875)) (node (lf 33538124849165) (lf 113262784577614) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 138550948364346) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867109) (lf 9127378952) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282175639) (lf 3277173) (lf 1098981670956613692) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 113259361976336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 9298239996915272777818) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712016057) (lf 882806686598234124) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914654638229) (lf 10939990040) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 9298086838244058185752) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 1062972118746890278) (lf 16040911015) (lf 16040911015)) (node (lf 2105567) (lf 9002956945263654748180) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9731907719) (lf 3162407) (lf 7748515307749944885286) (lf 9731907719)) (node (lf 8486322021408760414342) (lf 13087801408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906463941) (lf 1116985074618368040) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 1099008066416705644) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 3277139) (lf 15838576710) (lf 87970662170760)) (node (lf 61026049777679) (lf 981902379597906006) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540295949585891350) (lf 16643981396) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 138554908754148) (lf 7748515291257270468616) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330428900450345582600) (lf 3539325) (lf 9003002007648207601732) (lf 10330428900450345582600)) (node (lf 11511308769138242289688) (lf 9298023783451228373008) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876647) (lf 1004413776705437704) (lf 876647) (lf 876647)) (node (lf 16846315707) (lf 1098999263142838284) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551816850932691550222) (lf 878297595318222876) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 532543) (lf 100066027552796) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 1564742) (lf 16712016103) (lf 16712016103)) (node (lf 8658067521) (lf 13153894436) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 945857082320945188) (lf 1204359)) (node (lf 270365) (lf 13087604776) (lf 270365) (lf 270365)) (node (lf 1153027620231151776) (lf 8043708243428550230044) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 3277107) (lf 8707746001783609655338) (lf 2885902347)) (node (lf 127555698237606) (lf 16913031292) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071978770998050958) (lf 7600923344060025405484) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 8117233999950018412552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3490145) (lf 134156257230956) (lf 14161436819)) (node (lf 11289920815357025861650) (lf 7600761199080276983824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765561280206010400794) (lf 9298239979323086733370) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9150697582724241866934) (lf 9932275724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 774708755769425936) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 6715371531134182948888) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1004400583371014164) (lf 1876069) (lf 1876069)) (node (lf 139105067180253) (lf 9932767252) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 120952453726244) (lf 4630618117)) (node (lf 319523) (lf 878301994438541356) (lf 319523) (lf 319523)) (node (lf 1876165) (lf 9150359772062875484200) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652990688889487364) (lf 3408193) (lf 12348604472) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 107214866645050) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361377491) (lf 138550143057966) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 85772108734610) (lf 3244397) (lf 8117450199120411656248) (lf 85772108734610)) (node (lf 93696104730989123407855654) (lf 6715389541134645952528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 8855401038958056620110) (lf 8389369947) (lf 8389369947)) (node (lf 16712130793) (lf 11945787404) (lf 16712130793) (lf 16712130793))) (node (node (lf 15944730714125) (lf 981874338628845584) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 119856968712216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 122607894986788) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513899808129212) (lf 8117450179329202356244) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 111061815083046) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 878304193596047406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 8855256902879259574312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 115461539381328) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3162443) (lf 134153036005436) (lf 11745222795)) (node (lf 11068532865973856059428) (lf 1080977167783411747) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132995510293) (lf 119859653066816) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 120955406614536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 3375481) (lf 990899676335620164) (lf 12282159239)) (node (lf 1515577) (lf 131951059927056) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 1826879) (lf 1827031) (lf 1827031)) (node (lf 8389615723) (lf 990895278289027084) (lf 8389615723) (lf 8389615723))) (node (node (lf 846764701413228692) (lf 927848735823216664) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 139100906021037) (lf 9298239960631389061144) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 1004410480452206634) (lf 66528037642343) (lf 66528037642343)) (node (lf 2056415) (lf 801731996492808228) (lf 2056415) (lf 2056415)))) (node (node (node (lf 84122371432581) (lf 3375401) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 22542605918217) (lf 1335380) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765605060) (lf 783720898799976492) (lf 14765605060) (lf 14765605060)) (node (lf 16175194319) (lf 801715503818178568) (lf 16175194319) (lf 16175194319))) (node (node (lf 10738606216) (lf 3359063) (lf 127556905664586) (lf 10738606216)) (node (lf 11142328850567594819598) (lf 1135026963804553306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650839) (lf 131956025983066) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 990866690986786824) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 3441023) (lf 120952453726278) (lf 101715094462601)) (node (lf 101717107875993) (lf 8855364976076177129488) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892581) (lf 1004423672310235144) (lf 1892581) (lf 1892581)) (node (lf 9298289549712696230074) (lf 81369229459476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 878301993364799516) (lf 1564833) (lf 1564833)) (node (lf 1581247) (lf 10469670940) (lf 1581247) (lf 1581247)) (node (lf 16175145189) (lf 655423) (lf 16175145189) (lf 16175145189)) (node (lf 1056881) (lf 14093533220) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 548869) (lf 17249050817) (lf 828760191729549348) (lf 548869)) (node (lf 1826971) (lf 927848736091652124) (lf 1826971) (lf 1826971)) (node (lf 11806208975238779568160) (lf 7084387479601361141788) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712081641) (lf 14765514844) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268844169) (lf 3326251) (lf 11409080362) (lf 10268844169)) (node (lf 31338833158153) (lf 14631067738) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 11543412780) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 74772159496200) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 3539287) (lf 15570108496) (lf 3422740499)) (node (lf 131403384938639) (lf 5756068777307456864272) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644751512) (lf 138555109113976) (lf 16644751512) (lf 16644751512)) (node (lf 7986798647) (lf 8560199052099731406856) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 1597475) (lf 9003002015344788996178) (lf 10805780629)) (node (lf 136902151184537) (lf 1080943082922999824) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925351) (lf 1564684) (lf 1925351) (lf 1925351)) (node (lf 70926889558109) (lf 7231871355800711905300) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1597579) (lf 3227913) (lf 990895278289027108) (lf 1597579)) (node (lf 270353) (lf 107213658685480) (lf 270353) (lf 270353)) (node (lf 614467) (lf 1134992876326518812) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1004418177973239864) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3506487) (lf 101167015591986) (lf 11476885643)) (node (lf 32438747504683) (lf 107214598209590) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 8043708252224643252268) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 828737101985251336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190542357) (lf 3228003) (lf 8560118010396182773810) (lf 46731190542357)) (node (lf 837769598262853778) (lf 6346436645261274316816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 963875879145603136) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122665) (lf 1098959680723648524) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 9664225296) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 94568200896536) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 105013293219860) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719037) (lf 134150351650836) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 1098993765584617508) (lf 13221568645)) (node (lf 1466531) (lf 927848737165393964) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 102265856147496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 14965932102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3547567) (lf 127555697705016) (lf 1140973579)) (node (lf 1417261) (lf 1135009371618508858) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 131953610063926) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 93467615510536) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 3375473) (lf 8707809059874974351416) (lf 3691192343)) (node (lf 135802102669491) (lf 8855211853688846254096) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 981902372551442516) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283577) (lf 13556596748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569869) (lf 1135014318145765392) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 7600878297068635340824) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 1007735) (lf 1098959680724058132) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 134151559610406) (lf 13745036271623)) (node (lf 100616656707719) (lf 1080971124630487086) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 8855301938875533361192) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 134155384815696) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 120959433146436) (lf 7600842263877932630150)) (node (lf 129754989961386) (lf 1135020368882270286) (lf 129754989961386) (lf 129754989961386)) (node (lf 12544308438262509879316) (lf 117661569302606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250566740) (lf 828737102924939272) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13745439023113) (lf 3187075) (lf 945863679390908484) (lf 13745439023113)) (node (lf 66524279136297) (lf 9150404794865009737744) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520221159456) (lf 105012487553032) (lf 193520221159456) (lf 193520221159456)) (node (lf 8255266907) (lf 127550328717324) (lf 8255266907) (lf 8255266907))) (node (node (lf 990895282853224596) (lf 1080953530968047640) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905906333) (lf 94568469331996) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282160193960349040680) (lf 12819251250) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 1958111) (lf 1062940778772611108) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157563659344281792) (lf 990889780730806308) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 1080971123422527516) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705568800) (lf 9297996768450533867548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150666052579048063144) (lf 15839256684) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3408175) (lf 127554758180906) (lf 1138699)) (node (lf 10920724715757726105608) (lf 16107044931) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535523106831) (lf 138550008840236) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946281) (lf 666607514057605128) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3539291) (lf 127557442535506) (lf 10403094675)) (node (lf 1071961176664227982) (lf 7084234350616960499728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278171) (lf 9150512902146787754038) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130775) (lf 8560235080896750436360) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349897) (lf 117660831105059) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116998273120780440) (lf 9150666003643397701648) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990891) (lf 14965932044) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672658419804) (lf 93468420816916) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1089541) (lf 3244301) (lf 945863679390810148) (lf 1089541)) (node (lf 12953329821) (lf 1080956280485314600) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 122608163618876) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 3359035) (lf 115460666966066) (lf 15944059559947)) (node (lf 90068884478223274941366282) (lf 1080963977066709046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 8855401020266358947884) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 909801896485879816) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981044251920580612) (lf 3178857) (lf 7231970454783723536440) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 7084306408210998558736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 1135012667535818816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515448) (lf 5369004044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 878304191582781456) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 9150359763266782461976) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 1062972117538930708) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527069) (lf 7231952420594004721684) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 1099005860212703268) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 981891932693938220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908873) (lf 117659019165736) (lf 1908873) (lf 1908873)) (node (lf 15906726061) (lf 134148203790399) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301723147) (lf 3260741) (lf 12617039932) (lf 5301723147)) (node (lf 33538124898317) (lf 981890282822516800) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 12482936890) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 101164197019656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 3539313) (lf 9003056044246666379320) (lf 5838921751)) (node (lf 135801968418983) (lf 100065222246416) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492372788973043740) (lf 1135026961187029076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249018089) (lf 15570108428) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914386186389) (lf 774708756306296856) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311917) (lf 9150449835259330035736) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040927463) (lf 12819152934) (lf 16040927463) (lf 16040927463)) (node (lf 2105595) (lf 990873288056635412) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9739988966106397196292) (lf 3260709) (lf 8560118003799113007142) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 12483584058) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 8855364989270316662824) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 1099000918718709842) (lf 7449960527) (lf 7449960527))) (node (node (lf 10035389081661512728584) (lf 3244369) (lf 655430) (lf 10035389081661512728584)) (node (lf 15839232173) (lf 131954482479188) (lf 15839232173) (lf 15839232173)) (node (lf 47834326425623) (lf 14362001492) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 8117396129536604045320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 8117513256112264724548) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 8043645186436697161744) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 14966390792) (lf 843877) (lf 843877)) (node (lf 16980599003) (lf 129749620490252) (lf 16980599003) (lf 16980599003))) (node (node (lf 516123) (lf 878294296783290396) (lf 516123) (lf 516123)) (node (lf 9298023808194401632412) (lf 9150359765465805717532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136905372803303) (lf 14966816828) (lf 136905372803303) (lf 136905372803303)) (node (lf 8658067577) (lf 11945787428) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 101159767834660) (lf 1335429)) (node (lf 2214830105) (lf 878296496611885096) (lf 2214830105) (lf 2214830105)) (node (lf 869299194305118368) (lf 9298023790048298139676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3522863) (lf 9002839863767970807850) (lf 5033271307)) (node (lf 128104447402121) (lf 16643981379) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 7084387488397454164012) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 7453151213295266594824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3408225) (lf 134155183489116) (lf 14161207443)) (node (lf 63225878437907) (lf 6198808649475800924176) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 8855301948771138011194) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 8707908112678497615880) (lf 16577781975) (lf 16577781975))) (node (node (lf 6789122479188201341064) (lf 878287698908119056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 8855139800492854706200) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 134155384815628) (lf 1990819) (lf 1990819)) (node (lf 139105067245805) (lf 107762072190996) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 1098986069003108388) (lf 4630585349)) (node (lf 864779649611399312) (lf 11544059948) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1459221259480481796) (lf 774711500521963560) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 122608700489796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740957888517) (lf 3522875) (lf 134152364916786) (lf 24740957888517)) (node (lf 102815948431499) (lf 927843788759089210) (lf 102815948431499) (lf 102815948431499)) (node (lf 63227757748243) (lf 11677630510) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 1044909887320260616) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 3342697) (lf 7453367412465659838520) (lf 86321931657349)) (node (lf 30239992635415) (lf 9150341744470226436112) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1080977167783460942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 1044926379994693644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 89619862028304) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 105563317338136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 1564708) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131228) (lf 9002839851673342902292) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 103365233573926) (lf 4765048839)) (node (lf 30239724216359) (lf 11678277678) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 138549740404776) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 1004418179181199434) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3211591) (lf 120958896275516) (lf 9731956871)) (node (lf 59927477723173) (lf 963883583041880142) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 113262583201856) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 111059801817096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429659287) (lf 3309941) (lf 990895278289190972) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 9664364560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 9298276037806919712880) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302812360888) (lf 1044936275599491084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 13087473688) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 981868287690965016) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927)) (node (lf 2105535) (lf 9003001981259928535060) (lf 2105535) (lf 2105535)))) (node (node (node (lf 92919001325703) (lf 3227943) (lf 9002893904764476096550) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 13825761358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611403) (lf 1134999473396285480) (lf 15906611403) (lf 15906611403)) (node (lf 110620845065368920025317422) (lf 666607512983797768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731948680) (lf 3391829) (lf 16375513158) (lf 9731948680)) (node (lf 11142112669538808283150) (lf 1080981571400237142) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1540295949585793046) (lf 16912449620) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 138555110105316) (lf 8117450172732132589576) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 84122774184073) (lf 3359103) (lf 8707908145663846449220) (lf 84122774184073)) (node (lf 106115288719529) (lf 927820693713305616) (lf 106115288719529) (lf 106115288719529)) (node (lf 942183) (lf 122604673957896) (lf 942183) (lf 942183)) (node (lf 16846250203) (lf 9932406804) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 10940022812) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 102265050841116) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 1826886) (lf 136904835915945) (lf 136904835915945)) (node (lf 8658034801) (lf 573476) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 990893079265738788) (lf 1335431)) (node (lf 2214797329) (lf 878301994170105896) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 8855364982673246896156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 1004410481391730744) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033385995) (lf 3309875) (lf 1044928579018211370) (lf 5033385995)) (node (lf 127554691580040) (lf 837769597188259894) (lf 127554691580040) (lf 127554691580040)) (node (lf 130856783569038) (lf 864785692092792876) (lf 130856783569038) (lf 130856783569038)) (node (lf 141303419347177) (lf 9002677715489687502856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7231952437086679138354) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 702640712344371216) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191374874) (lf 927847081992372288) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2039929) (lf 882786895388639244) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 878296495001272336) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 7084306412609045069848) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1004403881905946644) (lf 7315726437) (lf 7315726437)) (node (lf 139105067180221) (lf 115458653700116) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 129749620490276) (lf 2483200005)) (node (lf 352291) (lf 837764099630121004) (lf 352291) (lf 352291)) (node (lf 1613957) (lf 9297933724652820332584) (lf 1613957) (lf 1613957)) (node (lf 13429734148749317144620) (lf 1098986069003108415) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997286160605194) (lf 3440961) (lf 111063023042616) (lf 9887652997286160605194)) (node (lf 8633913991695816810658) (lf 963877535123947578) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953375891) (lf 1135002771931168814) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 6789149491433807593480) (lf 16846332147) (lf 16846332147))) (node (node (lf 83572884127876) (lf 3309933) (lf 9002893914660080746552) (lf 83572884127876)) (node (lf 93696104730989123407855638) (lf 6862963493724590800912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 9298140911126400680014) (lf 6241869853) (lf 6241869853)) (node (lf 136905775456441) (lf 12348489740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 981891930814890000) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 131951596797976) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611204) (lf 122608163455012) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 11140726822) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 927848737299611694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 9150404808059149271080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 122609640030288) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706443) (lf 3195211) (lf 13153910852) (lf 13892706443)) (node (lf 11068532865973856059404) (lf 1080977171206242382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045589) (lf 131954281152576) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 127552476479496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 3424633) (lf 1062957271447289924) (lf 14429642887)) (node (lf 35737953558569) (lf 136349106503696) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 122609103093823) (lf 1827023) (lf 1827023)) (node (lf 8389615707) (lf 107756837699596) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084564) (lf 963859940656201752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139100906021021) (lf 92369446043676) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 105014769532970) (lf 66528037642341) (lf 66528037642341)) (node (lf 2056383) (lf 828753594659684388) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9731907717) (lf 3424553) (lf 97867943788586) (lf 9731907717)) (node (lf 57727112241189) (lf 688195) (lf 57727112241189) (lf 57727112241189)) (node (lf 15839346884) (lf 100067101294636) (lf 15839346884) (lf 15839346884)) (node (lf 16175194287) (lf 828737101985054728) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3408215) (lf 129755928952906) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 1135026965952036954) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 136354072559706) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 1044909887320539144) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893321) (lf 3473791) (lf 1098993765584617542) (lf 10268893321)) (node (lf 136901614297257) (lf 9150512881256066826256) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925349) (lf 1062972116733624328) (lf 1925349) (lf 1925349)) (node (lf 2072701) (lf 945837291111481364) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 837759151358033948) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 119857237147676) (lf 1564859) (lf 1564859)) (node (lf 132506789388457) (lf 1564752) (lf 132506789388457) (lf 132506789388457)) (node (lf 8657969217) (lf 14764703780) (lf 8657969217) (lf 8657969217)))))))
set_option maxRecDepth 524288 in
private def p39996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c83b52e59b6239bc26b8e40a5c743b47d384d72221132608e84c8a5c320042b4923f081934660ce84af0a393436216862f0b35326e68c8ca10786326a634c58b004209d21dcc3ff0771317e0fb8201032d2f3e30b80950af60abc49688879172221a5e4cbc906d60d8462f4bc998d20d946864ba597922e941af8bcea5bf4b2c115820103c14b7608984caa5b70064010808ca5b34b3c96952d7803a023296ac55d0a0d4b4e02e8274a5a3156c2ae84c4a59f175c2ea87eaa59b0acc1db431b84820c6a965c22b032d34661e383cd1a314b2616d8f28a58f10bc08984c8a58b1dc41dc52c3a5863dfc2678f80a587137426b9042a46b201491a52c1900e106a95fc42f0991459649a8829922620a28b0d16122ca12248b651d18486174c138488da3a2223235bc0cb05f9172e2e586b7067215ec12f882112590eee1ff83baa57b0ffc3b883baa57706ac0f152b98c5e02ac16152b7845a03e2187c403061d4ad61fe822f082d4ace2d185e8a5630c2c957c6870d06166a21ac42308694ab611f809505614aae2d18438a5533b3c0758f3ea54f4a9c9548cc306de3322954c36106d23382953cbc117660d8c5db52a58fe21e428e3c4270c3a471c94f52a3807a10ea950c3ff0d7e1b0c1db529f847e0284158443b8b5210ea468c91311a14a764898844a53716e43d886eea5331ecc37852978846070c8fe92291e2b234c423c8b9108d249e49384df09a63c42493cf0d09b23c52441c5870b121df243bc7db0fba126241cc5b30ba6496a0a5c4a9044e1ff433683fb01960e5c48a891b12f2252c42e888d12ee20e44a4929505fa03b407786990d360a942e3804f012a00c430b859f05622214441891312b620744938877001e15ec12f814b0e0a07d43e681990eb20eea94ac66d07f6032c17d529381b203e2948c3e5251f201c8da528d8cda18ec34c528b8ffa12a42b55289846a46d2943c4230b5210da942c09524214a0e4408868a50303f441f527fa4b6200c3f547518e7e1d443f5527d81420aba07ec967113103de07e81fb01ed49ee118927981b603d293bcff504fa416293ac11d09990cfe1fc833ea4e700dc21b806f24e32094465523b87ea48ea937c037086d49b601691b706460d5a935c8bb24d325e4446526783fa083c07a52659eee09f47c252638ad60724930c91724bf25bc42a525da3a2239292dc76d0ed6166a92cc0d901f5495e7fd905f04fa3b62139c24304e549561fe880b06f6107a929c3fd083d49462da874b0c1d493e0f680eca49b1dbc2aa87bca49708d407e5249833a1482923c66d0d354916336825705f912862af80e50941490e114923b248315ac91fc8c3123b247c48e523d87f20d7c91dc229081d48e63b481a5074548de1ff8779246b19e43f552338ab60ffc3bd87eaa4631b3408e832aa45f0364916c23501e548ae35e859b03cf1c3437941e583ca07dc0f3520b8af6482c321522989c2040c09852278b4a0942912c5cd00ae111a911c24f244301c490fc86b104b25a4412521d8cfe1a9a90dc2d704a5486640287b6a42f24f4436521584760a2c12852138516093a908c03101d602f2907c813119148362bd920b9272259c4915209847600ec16c8252a40f1a4c30a863ea40b185c169863ea4070eb41095201919a24f64ad893c9037206c4aa86e4a3ff1c6c0b0835691bb23744b388c88307060c0bb8212a3fb16b402084e1087547ee34f869d0fd547e6365877b065947de26c8105026147d62d78252a3e708740fa856910ba25e448a51f1826247be4378843928a210a8f6c0c111ba259c41651eb8e6e1d0c3f551e98386030a8f3c1490dfe05cc39991e5909e247c4b151e38cfa1a9a8f0c1fb03f20c3c3f08358a3bf19fc18751dd87f2051c38083410e661aae451897912b9050e3b78532827b050c00a813c8c8b1cf43a787ea8c83174c14a834900c209d22b8c6450ae21902352c6a50fa61aaa8edc6150c8547662cd868b0d7e1faa8ebc5750bcd4756087810d0425207e44c896712a1001e2e2881f000d467e201830c8f83157c250c68909411efe3df87cf0f8121ee123919e893b157c24e4821904221ea8e9c87911b7244c46d51d192f2251a46ac96711b9204e40988d4a39f23544b3892e9103259c440481f91b617a440f8934a39b235c46f51c9925e25448e448f5903623d2003c0070002472e2e28444926317a440bc817126147262f485770db9227640d889c91af205c46b48f391c2256c47951c788ba238c44251c58c86470e46e896712710c26201830891c7207c471487592ce21d244dc89b12b6220a8e0c5c70bd146fe0898140a37b246c8ddc94b107146e611681de82bf056c0af802ca36f05740ac802c82a3054c0a8802ca36b0ff420e51b38ede06b429951b1819603ba8d7c6a70b661aa28d6c55b08c612728d5c3d7045e10720f9c1f303da1d841d28793235322bc4bc896a881b0fd420646f782220caa378c6f70b021bc28d3cf3905b242428d2cf2920060b4c7f451a384860c0415e51a185b23d4a8cfc1110d860caa8cec1f90402078a8cdc2430042162c13b519983f6080c0f1519786860e3a127c23b049d46563eb87cf03560ee28c9d0db0d2643628c8c7d70faa3c6e02f8061042539de8c88e77006200d478d4e77a3223a3c01d8e76a32300cc01c803f1cf1463e16882d71fd1) (ReplayFast.packedGroup 6 0x8f412f425d847a097217ec3fb05f90bde1fd82f688bb109c22e433d87f20cf217fc3fb05fd0be61fd82f884a308ec128424d84760932129c23b04a50c76120831c8633090418c440b87ea102a204c3f50811101e1fa8406886f108c21b4433884610ca25cc42909711116212844490c3231c43048c5918e231245bc8c7116d22a646388a8912f231c44b4851918e214241ec8c7107907d648f81f491f7247c47d4859923e2162474c91f11d122e648f890c9077247c41d484f923e213a439c8b910e520d645c8834905722e441548a191722282007c913001d244648989109067244c419494992962522473c94b11cd224e4a588929117252c44548f992c223e2480c961120125564b7896c921725bc48548f792de23da458c96f116122264b78888925325e4494481d92f22072484c979121123f64bc88fc91cb25e447248af92f222ba451c979114525164a2895491df256c47748e192b62382417c95b105d19de4b4867691db25a447648ad92d222b2491c967124520464b3881091e3259c47847cd92fe1f324bbc9830f99250e4bd87cc925b26043e6492b92fa1f32494c9770f9919de4a186768af724a42bd4925924a15ea491c9230af5219e496857a90cb24ac2bd41f590ca07d2431c86303e9218643381f490bb21840fa481d90ba07d2007c81d001d206640c800e902b205400748119022003a90dc23b0b4e486a1d1c3f707450e961fb83a488b7109c22d445f884e117a25dc42909754c36114930ca5e30ffc97841438ab6050a960c3fd25814b4e12192d29a1b091468652c587fe4b1296ec42f25b94a2e113928aa5a3200491d529f8c3a4a7a95cc235252549d63669274a3fb108c8fe52098b5648228fcc24723f148e61fb9238a44b109491251df8806477a8d9c55523650c2e201830a8623100c18842bd848a0af2160c24505810afe12282be8a5f156c2974471885a11c237bc2470ded126e2af849a8933157c24c449f8abe127a1aac40106a90d66200835886b710041ad44c5885e13121dec3ff07790ede1ff83b6876b0ffc1da4275848609d2138c24304e109de12182768587091416151a38146468a193c247064d0cae123832a899b10bc26644c7885e131a137c24304dd13fe2ae84fe86a710041a9435788020d5a8d5c3ff23550cbe123832e8653091c194432d848e0cb2162c2450589132e21784ca88330ff420c441b87fa106a20bc3fd082d46b633e91ac8a6f156c29b45338ab614ca298c55b0a6114d62ad853487030e049875291885e4b42634c245257116662cc8c68a46308bc94851ff848e48c2482c40123fd190612186408da7341c3788cf50da6401220fc5b50ddd0a3e1478905083e2f0462a8f770de233d4992844b200a13847fa5325a64a3a8a99ac67f0d514a06081831b250204c2999c12719e94cb607d924b80be09ca20fc3fd24963f7c9968235083d4cb65e0932d18a9492e5e08c5507224b549258045027e043408985070e3613fa925d24b1d454cc60b7932f923221364b0884ca6530a9c7f44905851e0ff4119841f051e0de40c68cc907f23ddc28186f119ea33ec4829004861b09bc13a85d506190a3e147932799c2341c1df931aa64b01ac9924855a43a32ea425ccf5042e049c2a681cb10aa25bc425817500ca492e035924b16bd4c8e18480e101b2023242fc85f03e94c6e67a902b8a8e4b82804c1cf04253de60208438913304c4422cf15087110762c486ee851f1bc46838fdb108a4c6c99183fd08324c8c5e08c5507220cc41a18899264e0ff41e983cb191a334c9448b5f083a01ac0fb9329076a32ec15283fb01960bdc43e828e913340ac7bc900902060c6c44c896712a21b8c0939326a65b4b9c5af806b1d4d4c9e98c8c02a637211498d9323872a3fc2422cff1265a4c5c422490589b21c240a7834109ea229c452c91f120921fe4b088a4908b3154670838d0fea0cc41a1932307ea05947bc8409201222fc0818961063621fc44f828f122600cc422932702554cb60c68ff0a65719fc351532985660ed2118c23101f54c9e9838cf4a64b03dc5af532387a20f146018cd304564c860d581dca63f1b8c98ec43912af23444ab4f8d82062f227c3cf871f194c6e98c813c90fb49a443e5319845e46d298bc23323694c5694e8956860f1fac1838212a627038406e802c8873108c21c53118b160084139530f88021c440aa8356a61b20042b4530b9f42435c0e08f4ca60720042a48127173e49849815075a5da1a827c5c3c3260d132621784c89f0f3e1c7c584e120e93e1e26c84d51f0d4c261e693078a924b82982c40301b2477a981c21b07864c060cd81caa5ff13648b752fd89c213648b852fb8ff24bdc2578909121625e44b7891511fe15a40f484f4a5f31fe42a48b9f043a24840e5885b918e216a970c22925c14bde0d2876925eb12bc28f52f3810e08c40cb52f18ee20eda977d2c3205e3dec2699030a5db19ec33c859aa5d710040aa835298b308742a487f90ad21cb45e2c91912bf25844af4b9f843a15242b44b9d978a31645cf8363173931661b7836918b12f161b8836706da2f12974c5d30c1d4b9e02e80450119326e07e88c8982b3f5c8ba84d7230d30363e887d90f6d2f262118041025e3c5421c44c98d9a13225d2cbc917492fbe64d8c15181a0f045f75077835207727c6cf8d20f6)) (q (ReplayFast.packedGroup 6 0xefc681936919c208a442587ed081a230c48e93cd26d2212c9c7880f07be334c1f3822d27214da69c7884b1a060efc40383e107ae4da468353bb835a14d29c7c84b0fa6340c9c793a1877e300c670821d2792300c25484a316be33b49e280db093a118c9dd538f9806212c4038d070a9608743f68d0327ae15ac9d0938ea7af212c3e98d030952128c5af8ced27ab036c24f53d38c6612129e8c20301e94f3e0ce8545275f1d7c290538f877e4e52425c3bf1a06212c9d783e507be0f9c67087ff0452103446188bb123a49a49c793cd96be4f2e254856ca71f340c6468cd3045a4e3a9d7d3af278d4f269bc9380a78f300c9bc93c599c20efc97053c388c614d29e0c5ab05b248249dcd2170c854ebe601884b077e0f8c1ec93b9275e340c669819b16be323405a937910ad4efe65d82bf277b0a9c8454857843a215a9ddc53f19fd4ebe1df8c55051e340c42583e3191a0f646699379043a1ff40cd856b122e247492f81cd05b20b2c9d753b99a0612a45af84a319da4ede06d93b5846a03e29d7c895116a25341d287c925721a5c65d827f05f14e9e2a884630901212e1df8d0710964e9c6708229275e4ece9929380a7632f041ca836b21814ebe68184a909462d7c67693ad845a0b829d4c46701594e9e6818d0710960efc1f083d726d33234669863b274e4da465d8ba516be4c949d453ab88c612829d4c7f1272a4a2a9b4c76123ba19b4153894724d222bc9b482faa74f08bc9d2c4a909462d7c9d1c2e119d907ce3b0879303e625ac93482fa9097340c68387f1077e300c425854b043a15ac9c0939519c24e8631d935ba6b632329cfc94d0d35212e6018d031a0e1fc41df884b191a18ec2a5821d0952128c5af8ced01b615a448b89550f261d7c67f846309354e760db877b0a694e6e4b9890f923a15a2425cc0318aa340c1df884b121e33829a4c1270395243e9cb88c3123a4d24683484b877e0f54669819b109612a45af485190a2243a425cd07046a03dc929808706ba212c5e05399843a15aa9cbc21b27254e5648b891b12aa25243c987c90d314e4e3ff840c85c3036c07c428f85c22d7c147938d1ff50b8614782e107ca0f9c646855707be334c11693910cae120463491a4a72333841df8229191a200420688bb24d2340c9c7c0f9018a036465d866d054e0bea9bdc83b1185222e06c919e90ab200420642e185c24de460142e198060a3c42a82e116bd215e945926103990b8610e83bf271a4e0467083e307b2323466980b50336073442b925f2376222c48b80ed05c24a2c066863326f54e3625284a91a0633b49c5c65723c5215642a9389810e03da9c3c56b123a22529c2c1cd24be245c2b4538381b24d829c0c801248210329bfc0cd09254df64a4869aa6f7340c8f18cec90ab300c42a93798a9233d29bbc9570dcd21567ff8bc118060a3c3da8539043a0efc2a88cff19ea067409381cb25c2214c92f8ce1115e245c1f183d90ad2323466987c30ffa0e9468182a710a94dd63b78534a6e723144a75371902223229b7d3630ad94db61ae8172a6d7213c461536983da0e929b3c19d0ebe4bd29b2c56b26c724744a653618cfe467a9afc689233d4d7633a82fca6b7245c4aa8915115e0efc1ea8cd303361d841d28793054a18cc1745359a376215a9abc75f0a3d4d564aa8942a6a715a49a8c793269f255448b46d3a51646f4077428f8da60a3a993c2852001498e0a49262a5f7230c48e930c851f0a3c99351ad8cfa46b497d849ca69b23444324887910e219a9a5c8c3123a4d262a5930ca68f24a448a5345835a33fa9a1c22f24a5016e02c805b04254d060078864a67f16cc307533d8466494a99dc1f512594ce60768699107a253a147c28f24a607ec11a8b5f1ff612942548ced1a064cde33e849ea653006c046531f8b5a4c7a98dc5b325d10a3e68383bf051e4c6c67053258a8e33d2987c67d0d414bee67f84530ebe492296cc0cd01dd4b3633e86a8a4df196c8f1428f851e49bc966844b1fea1bc467a900509c2136c7ff81db1eed4b3662a825507c20f5c2088ea324ae4b345af80eb1e514b366698c8d01f648bc06a8cbb057a4ca2964cff50b5a4012958c7f3252f152c2b4526f9806341c937818d0a060de467d8cc90de233d40a787090fe608742a585691232240494b84f4a55713547cb52979eee1364802526f98062f0409e926ea51b010498f52858cfe0c2a93ec8b712411b6e08e86cd06590a3e1ae86db051d49ce33f8966a4df4ccc7bb46db9a0e1bc467a86db200949b6008801d0281498e4268172a4871e442d3879282970ffc0a5430788060c1a5e7c23f179d48f6200926c861b090c18652358dfe4bea2e5c23d0b9548a620192b0a44f090c96c51f5843a498a8f4c42324e547262d091c8a3c31fe42b451dd8fe24a328e5c03923d1471e1fa9242a3630da48ee4ba5845e4a4a5cec0372555260e3b69234930302848e3497f85ae4b2235bc3fb0d6d25f620192cc92f72e745d24839848620e221dc423087525e6211926e92df010494b496d8c3a49f24b4c2d32509259e40686a692c307f48f0495b884a472a4a5c03f23e9247e11d92269227200491e490d808248a2125c23b0495103e1fa840e85f70fec17d42b1847e0ac2157c23f055d11862138460918f08948d84443884a110a223c425088d0d061fc834084bf) (q (ReplayFast.packedGroup 6 0x503e2a587f30ad5500e4039316a77f0acc3e787d30776080c9f35247923625248dd891524d2032c33692470d6e0a140775369a7ce25463ed83ba91231d841d2428f8c4a0afa057d369277e2d7c2528ced015e500c68340af851e254430583750cfa5034057877f07d606aca078891051e2544305867d281a33841df853d25c1503e14789510c1619f4a068ce1077e14e4970540d901a1aa2a05c40d0f26255445e53bfa77e2d7aa04c137026a00b2a03c26106b208248ef53bfa77e33844008227077e50169ff8854a80725449c5c8052715500615383a4a77f2544057828f101a0f841eb8c8d19a6182c354867f277d4c9641a886692a3340c3fe8951015e4c941f28ce104520efc9c993ff91864ff648e856ca7931dbc9e3c1ad27852546057828f0952128c5af8ced045a2542992d36926494dbe9b78698a64b341c68183bf16be089c9e38ce1264a03229e3c0af077e0f841eb8c8d19a618ec3b0932526a14e862b6938da65e05ca9a8c7fd26a24a2a952c60b261d33ee2298492816702d49d040af815e0a3c9c680b319f60a3c2518ced0112036c07d8235278d02ce0598ce1180608741df93c8816702bc9528d0301660f646698805191a195c353921d277f19e49df53e386120c3c34182c2a54b300c10e83bf254a4f2467052a598061ff49528cfb051e2a4c11a8bc124a60d741bb8cc9028e4f8c9bc9104a7c7087429c856b19ea246409393e2a71b340c32b93b299f72d7c05793fd1a0620149c68b5f015e4ff468188050cae478c67680cd19f54f5e2ae93d699f702bc9fe8d03100a300c0598c8d016a086414783bf01da20dc8dd88af1236230442a8ce107b22a4c6698bc107ee066c40e81450292051c67d8cc90ada1c6c1bb83570f860c4c1d153fd98060efc0598c8d26f21c1a9fdc5b127f3010c9fbc43304a24fce43988d2a7e346f42b653a181960a9c0769295272b49a441b52a5815e1f4c40393a0a4f308240cb40b3815e02cc32c93b3051d493e205936b02e52a5e8db835881674da4059485781a61252059c3bf1a06300c05783e319c22d7c10d9379019102be6838c03015e0fcc64688571a0620341478a9701652e963bd8536952f152c3f9828f152e12945d24a97816a08741df856b122e246c92f91bb249d2a4e119838324a5215e2a5828f077e1c1c5af823510ae128c6768951811249e242bc3bf0a9618ec3f9821d272a15aa383c21d095202d49458857123607b48dd80ec815f02bc9f88d0286eb196c35242af8ec2066c1fb854b0fe6087448a8917115e497c4aa83a50746072c0e687930f22490c04a86170d6a040c31f8939110203f449182af06361c1c3398928815f300c683854b043a0a3c1df80af19c202cc064c4a9270102be14780af01674b345af40af87aa334c3b0819b07ee10142a587f3043a0a3c13c83bf152e2a4c2548857251602bc0598915122e2484457925f12aa0e941d181cb0f264a9492186170d6a040c9f980c911562544371812706ea43029fac15506ad4fce07e892306361c1c33489288193087454b8a9307060ddc5e08cc9024e051c371886112a2032440853f1a7be0a3a9f7c0b51e914dfe335937ea7db10349bd80eca7d31dd49f453eb81ae03ea9f4c1af064a0ef29f3c2b3233d4f969b98698a7c721340b753e19212214a9efc65b2767182c3525369a59a0a3a42dc85b12e94b3604480f6974b33b4425c60b25990b860d2876907490a3e42582e1100a0a3c32b921d19764ecc60183df07ce155c6698ba526d232329d9c3bf26f24d6c170884b100a195c353921d197619e414783e307b2323415f8cd326d30a9c8d342e1a6d20b8467082291a0e0efc9d953c5834a14829b4d36905c233841148d07077e215445d926927be0fac0d593e116be129467693c50a7214f444853e198aa2a6454a822d01ee03e4062820901b2035406d80d7197633b433a82fd00fe021c12a8257005a0e54664831f06a54f7e1df82e119c208a49b48855117649a44258d070cb64f7c5af84a519da4f1429c853d0902118c67f53c585c24f129efd2b701b232ec99982a505d14f7606c92b6a6d30b846838c030a964f129add2e119c14cce06280db05f619d4676490f82aa0d62170cd0705c24ccc48793252209243e1eb8cd307c23234117884b101a0a3c1df853926b62d7c1138f490596243a9adccd3191a4ae407c8cbb01aa0a9c15e908aa6670b846838c0326b64ccc5af535380ba09ca5d2c2bf18d21924240490f8ec21fcc2a98cff034a0e9448788b4912333fc3bd93c285c3212c1708b5f094a33b433e8d07101a0ff454c8a9523c646bc35486330cb619242f8859b11220f5c6698761264a089c3f983bf26a52246646855f1a0e300c1f8854b016a1dd43f586c7112211dc7a64891893a128410180df05820ef2170cd07109620341df823524a60d749b48c8d05c233b499983d7174a334c65d80f70ec2034c153867500ca021c17d8bc11122223c111884d11620e940f58172a667212c6838c032712152c10e880d046a494c1ae87f3178215a448c884d26664f6e03280f6a7b34d442b5535b844e1fcc1df854b0ad6245c48d925f2376493c05a935aa49f493c0e653d78e361faa9d8cce1276231529e6c5d304e54e469bd840ca71f05240b95333a66605d29b4c3d50cb603e44b3921d01aa0ba433c82c49097) (ReplayFast.packedGroup 6 0x51b63b493c4a79315449e4546b83564b12a34c6c30de5519e11292950ffe49a445d840ea8cb02d47944d038ed2340aa1fc929287d518e0668219094a503c8ded1bd01d94ce63fe8227267109ae070826b061d218e43180eca7e3089c9f880eea88b51140d88326a8c316e4377545f809e097a9b4c68926d15176184820906b551168ff94450651516e31682c2a8b31d7c3c9484f909e229aa22c6cb0a6550ee249942d91ce246aa0ec3db2575505e2a3822327b14fbe0888326a7b315a49a78790a78722a44bb41f3854e07ca9d8c7f327b14e06217842d0a614da6072830e9a070a9c94a8d0307494d7e2508c6916bd4d6e23581b50a694d2e00e8138a493118c9244cf599ea05ca924c7cf0fa648ee29a82030939341e1bb9253191b1f443e98c8c90b7216c0e64d039162223a67ac84d10b933b60c6813c99c3168c21b4cd3833a147a65dc2030a693156130830b06121f8462a48e3892a124c2e288e308bd3236130830f18ab08241ac4c03833e0e8a5e0c3d526d12d7e072935e953302f454ac83511a51f7e4698436815f205c465407d80fa2a545af407d80fa2f042528ced0cfa1f7c68380af03f6127a3efccbb269502be6018cbb015e334c5e0807d094a33b433e87df07920f146468ce112cf196c4b347df8fbe2a56601822d197602bc54c8a9503ca46640f1923b01e91f7e65d8bc1015e2d7c62a8d07100a195c92487df0f7931565af822718aa338442a88c3123a33d42a3930c99a74aec6694bc19a062f049c08b5ea477011403a94469977300c05785571a0e48ec9ad93811a06512c67083cf19754e06601822d27014d6e91d8c030aae341c03e8b5f0952340c9ad8ce1079e507464653a587fe50b29bcc04500b600b29adc07d18062d7c2548d03015e50aa91dc53926b6315660180af18aa50ac68151ad8312011402d808c98ab08bc9d2807c9807300c9bc91ad19c2200462a4cbba7de323262accbb180646b4670821b0ad22484462923b01ee0224043944518a94d2e0578bc11a06201432b87bd0f7e1f6c3b586a11ba316d43794cc98ede4f0a65dd34b16be46b4670807d095212946818ced100a195c33e92490d42100c200860b0be232ec664838d04e231541af82571ba14d2e6838c03235a338410d934b28294e8e10e812728762e7a8d6d1ad015e512c6818235270301f425193a2a35b300c5af9381235a341a9c0cbc11a0620341fe924980fa02bc54c8a95094a33b42af867d0cae1a842f885fd24b61ee4a0b87eaa35b2f04681821900fa49240fd84a50fe6152c67691ad2667242448a8568a4932f04681880d015e46d25e0c4a900f9253e114938080fb253c92480af15322a5495b80f701aa035c03e8bc101124ec25e0c0af2492253c11692b70406077454c8a9501ae035407b807d178204848cc853900ca4a2420b87ed06ba088ca1d856aa49349249998c8ca8af15fc2c786f2a6674ccc601894f015e4a3c86983cd19c149269249333a666341a9a2c19507294cce999820303ee03e44a7533398060874601940f129e24544909269118a505467092b91976253c11a80af01f24a2486993330f9e0f2c1529344a8ab1db416154519216245aa1ac06b01dd33fe06680ec929f253c67f53bfa7e610e299cc66b019a4ce29c3d10905ae3fea67fcc8d015e47724a7ccff16be253c9df53458776334a4a7c0af21a633844a78cbb286a334c1e29344929f33844008f49044e02bc065894f1a06514440286590d4e0bac33287db054a1ef417d8539270d51467a48227129e340c05790d31a0e196c884878b0de2442a9dfcc0319fe338405790d307a24d166839249815e19841774cff96be02bc9248cff191a47768698ffb05aa3d2267fc0af045e50ac681923123ba32ec9b48cd31a0e4d149458915121244146838761015e434c2a98cff19ea1bc40d2851f221613543c590e308f24422924d24928a24efaa29c2950d514efe60193bf16bd5146a0e8d02a89f182c33e940ca83b02bc9f7c65b05dd49266018b5f24924efe9f78c8ca6d34efc15991b503ee07ec9b453e783f646d2924cc03283a32ec05790d30ffa300c7a481c72516245448d890912924924676866b0d3218cc177524989421a24072845308c64f9c67f8cd30ed24922a0ec0af21a61ff47a4941d038e4a2a03ec22d00fa00b40d3813503b95136135831f0059512e40692889123066c44854498cda49144468698a88f069c0d4802c91230f2c448544586d62f02a21c14702e54a3e11a928ea88306b40f14863a376218aa1fc9470d3150f60d592bca8774cbc0ba54238cda032c47588e5107a225c4a39422a87319b40658915123649a48dd894928474a54a1180eca86f1f443ec87bc928320d44a0543585660b92a19c2a7210550c638987eaa85f19d4249542d8eea0ee4363c6c70fd550ae1179429901a46d2a13c67505f5509611792baa8470b4c34c54218bd2507e40b886a91c7238c432494fa3ba33843fe866d283e3234a108699128e253c93488c5252a0b3c42a542185b60b4c42a926b2529507e3fe80af283a15b28eed2311a0e08bc3fe80af268a4a2c48d941d129247746465345815e14e429e934503c550763368915123649a44a492950d320a94a0dc63305d55066408886904a5505e35e86f2a82b0f443fa840ca8270864a0782af87960abaa08c0cb01d9)))) (q (q (ReplayFast.packedGroup 6 0x524e38d9492a38b025c30a91c508b93a0601d80351d0156a6085831d2b46094aa51c0432945569e4a2831d121a0f2c37255a58b5e1ad4128831b2b4703f443455a18e9a4a62acfc5b50d821d24379559982165662acec5b10086094aacdc5b1277f010c9df55998d7612eaacbc7af2b2b16e437a559390e22344ac8c5b1008610daac7c6170c8556361e28c82a9f316e4a7c558b8e9a1bcaac4c74d0de1561e4628964ab0b0c74433c8a110cd4c7698e86e4ab0715fcaaa558187fe10041fe8cc119860f0c5fa5579889e0a72a5ec6170c7d4fbe027827d2979342e1b4836f1a15485e1ff840127dd397626a86e29ca71cac371485190a205ca722c2d9049d378604b850b08bd377e2e280510bce01c425384449b9f485c31f4d6b80a256026b3cd671ad637d26b3cd671b6e373c13c828b2b0d35ae6b38d6b2af2560c6db85a5049e21ac40b8dff1b4f17146c2c6930bcd35ae7078d87041e562423a84792af2560c6db8d670b4a373c20084032336090c1028d6b29ba0174023827904ee093c2c3886910e223544198d85015a00b46ec80952a1e377c7228e531b4e1874089845f1cba11726efc0951bea56146fc4d85ab1211e4abc95831b9e0ffc201953105c60b1404780c11c0e071c6f64d6baaf2560c6db8d670b4a0ffc2018d6d051654ec12788711066551c05e8d6b011e55ca6b5d5792b0636dc6b385a51b0a377c6b58de100a20a2c0759222ab1355e4ac18db71ace169412995831b6e359c2d2887111a210dc6f85587a9ba35b2ac2c61d09121172abcd5791b6d560e6db803b1b0d5606244844491370e6444d4d679ace382a499c8e1126555fe2e285e6aafb03044a091daa39b473422e557b910a20cca8755799b9e0b1ca988dd90596361aa82c6c1257d359e2248df11b9e100420191d104f20a5c6b395051b6d359e02180371acd54862da87b32a4101b60b2806caaef00dc21c927100e155d617782e52ae718941625571a9fe093aab7c165179155b646d8864910f1874443929eaad70a3401b88d3119620ac40b807306d24acaa98c3ff0802100c15f9531057955a6414955aaacf21fc42e48e791ce240aab2d1e502dd558e2dc87af0dd9558646786b5128a1b8aaafc5230989537ea6f8c44aabb13847c654eb808653ac128555b80a201caaacc72b00f9555e01f816b050e52f2aaac58f0ddd554e36092c6aaa32a54a87554f8022007409f554d8f621bd22f2d41f0bc953ae435881729d5552e028816b00e5552619483270b12007413b5547812a02f2aa2c3ff0806550e31780ab0589550601a891eaa7f507c2f3553d8c2e248aa10c5a5051250829fec61d08b939869fe88a69cbb1224730850b1cb9369e73081c31b4d54ee0758dfeaa731694a10d421123d54de2d78250aa6b487c0395533a43e093a586cb0d06c62c3aa79c03f02d653caa98c587003609daa97c86910e221b446a8833127a117405e84a70c7d549e2d880432a4d54b604b9524a77f4efc129552b8d2618faa94c0a10c3a117aa93d4ff04a5549643888330181548e43789450dbd54863a4951f8d821bb2a8ec7ef23610cbe1ff8401023a1b34197551b8496542c05e489b80060014158889b063954661ff8403051d545e09793150dc554563618328aa270f0c66a551192820302a87c095018154361cc86172559542e417886caa131d341c755078f621bc2a82c5b12a0753fc12855018d823742a7fc87129fb234421b54fb8f5e1bc2a7cc6c10f5e1bd2a7bcbf917ee0f1460254f5838604c2a79c12f23de247aa78c5c500a2111aa77c1050b5e53b601f812f23de0942a75c5c5256553a6089813ea9cf094c37194e5928a21baa71c6b50dc5538636092dca9bf537c1af8365176d537e5cd836118915376200840329b7017413754d98cda1a62a6bc3f70ec224a2a6ac1fb040607729f6c7ff044a4fb2a69c04308664fcc12754d1848a090c18554cf898213faa66c80d1525532e40486090d451b1e36586c6a9931d843c954c783f61272a17c0d3285d5316052847ea877089c066943b0ad9530e11681e2a98308cc20b54bf806a0a1c2d794bd80e6487c12854bb809e00dc0399271086952e60db877b0a654f663f993d881af035406b802ca6f74dec20754b783361d841d154b58e320d6aa59c7f30a7a15aaa58c3e1236946463e99191061d33fe11384a519fd52be384814f068152b611a94a1870a5282a55c1490dfe13d2a54c87310cd529e2a58c76a94b0a1c80054a38b6210e2a50c80b24a5527e80182892231527676790c705163fc234ac9191236257c4a487330f961a529c2c21d033a14fc9c2548786d2521aa4dc369028e1c041a054999e9e0b6480054979e7e0b647f854958a7a152c5f6549382c213fa9d8c75f276152461118172a91f1bfc3974c95828e052464a5487828e521aa46c1a703b9522e08d8117042552260f192bb03520b0aa43c7f92743088c9d0548587fe06ac109548383560eeaa40c1ad08d214d2a3fc7cf0eea1de48d7859aa8fb34e42528b889a832dcc5c7c4a51a452dfe5bf8b8f094a35025bfc4a909462dfaa3dc68901ca127a36ec5ad086e255c36e5479859636da9d4c1a901be4ea2a3bcff31e820b2c841547587820b8615382e0a8e707548ea4855854e0f043b481a510aa0e9445888bca8e31894160543d87be50f2a37c22910a9) (q (ReplayFast.packedGroup 6 0x3534469843715d535362ad80930abe188c2388023011e004c01d8e0d0b4a20d443980c1049e21940dd82891a9a366c6b78189027135360a08d9e95d7024c23a8df28127024c6cd8db91a9a00ec70685a51bf6384416c8aeb2411357e0ed8d59831204f2575c615012e2baa6a6c03b1c1a169423c8df3086e234c4398d4d185637ba6a6c55b2bd130ae16a96409837112c6b44b9d889611fa5c1c10b06392dee244963296f3122449c88d52b712bae2ad887110da20cc49e80c10c8606ec06848d7808a4b5c09f41098b3e35d46bb9207127224fc46a88332b72129408448658b4a484a42ec0511c9915860ed855b2c15143631282c289df10a426a8b9c891f08a440092fb081d024e7068561012636b46d2848f1b4636c46d68da109b6168401e84391192235404b81ff040e077c277845b091236a2277c4ef09b6168401e8439119e25144648813084e35642ae855b0a1614446d5842f24ea367412086b529c61c8439389230c32115449688a50a1a13c427a8055088914362ae855f0a7e306a277c5c51b45123e706848f1b56142c6d4821103fe156c2af844b1b46359407a961c891f10ac04b84270aba156c93a8d9d098e090407f844b1aca368c6d480310912014440a88d72b75024e2b0821103fe156c2af8c2b08fa57c4247844b01ea024c72f8e491af212240758b770a762dea049c561185611f4247809309a2399c10881ff0896394407a8d81088312240758b7881271584615847d091e142c2778e0d04221f542ae81ff0fc6156c2af8d4d1a8e34d4575875706ba06345eb844b0446052407a816f170a213425280cd1232399c7238d611aee21742b68441006201ac0498787239113be615856108fa123c38f95f11c1a08442ae81ff0ab6157c283818d031603d42778e6f1b02399c728850b2c3913be2ad855f0e56389c7128e2109a2142c2448d34891f383472d84ef091e14343958e230a1f063496a448f9cb657c472b84d11abe08443ea855d03fe1f8c2ad855f0eae063472a844b1c8635d407a80eb16ee2c445c28b83091e05243b3850f09da58d2286ce5b2be2395c26882110aba07fc2af85071caa062c07a947c89df57c472b8e5b0d6638342d084d10852392c9f8886511b620a472a8d5f042215740ff855b089635d407a8e43006203ac5c180512b7613bc276848f00de2e14287850d2c694fc611d8dc29c9717147214cab894a03349f84819884e58fc0858818985757c47348e59042207fc2af8c2b1c76398c22580f5195530ae218847c8ac3158423e47df906a1f7a611c6250cc5158e9b186988ac31204af782110aba07fc2af844b01ea30ac6af8e571cb239546ba8e43184603ac287850d0a762ddc5c185610ac6123424784ed09de4cea615c21103fe112c07a95ef0abe30ac7348e63195735f4b1c8e4a985708440ff844b01ea57bc2af8c230a16397c6bc8e4901d6122429d8b76984707fc22582070ab630ac65596472c8a078c6118becac8f08440ff80f50ab6157cb234cab8ab61524655854b0cc2353a615c21103fe112c07a855b185602d42a48b84985708440ff844b01ea156c2af8c2b2c8f34d45c284a51c0130ae10881ff089603d4103855b0abe30acb2281e3183a12946e282d51c5d59163d8855b2c87151c6804c2b83fe081c2ad8b2103c6151c3d88b8c9847156c61185470cc230aab20c5a50076094ab1fc50b2b3158f6088832cab7b1b0cade563b8e5a257c495563584462184b1a563981d612245bc8b76ac6f07045fe5635891a15844bb563380ae173422248f58d664c548fb481991ea2062b18c8e12b712de62ae855b0abe2de42578b7aac5f088c3fc8569178a1ccab16c053102158ae0ed813cac5306ec09e56278292088c3f993310ad158961b891e6ac47232421951eda3da117ab10c81b119d587e2518d4aac3b03ac2448b7aac3707fc103855b0242070c0ef850b09a6308ab0cc39707d9585e2ad855f2c2b02ac3178470ac270444b08c6c30659583e42188cf086958360758b1eac171ecc2ac40d18efe1562067c0cf01a2204298ec4d5263958261d383eaac0f15742ad95eaac0b012409f5603822204fab00c12f262b4c5437255ff8b5a2f22a13c0d3284d57f628286f0abf7195c351482f8fce1f54351482780de02ec4178826abf31ffc3358225094e4df69be840eabef1ff4254928b2beb4d8c34d537da6fa2302af9c3d9058557c62ae855b2bd957be3609290abdb044c26355a78d6a040c21c88c911a6233c07e88472b4d57ae2179274abd31ed40ed85588f2b1fcc3ca55e7984e14f461155e58ef606dc1dd540b8fea1d7ca0555e384660e1c92955e184860a72aefc5470dae47845e2872e815f02bc2f355dda9164afa9e8c1f727a1576e02b825cabb30b644a54ecb85963b2aaebc579097554be04b86152a5d574e31295d2aba30b54ae84831908620c2a95c3a718d14836906952aabab0b5412955d3874e0b0aae8c1c123e2094aae7c59f1b4e5736a0f824eab97059428355c987ce0bbaae3c0670171571607580c2ab871dfc2b84109812e02f2049c4290212024c40855c18326060410955bf835a14daadec3a7065956e604b95b8ab7717140288444ab73185422e4d6b8b8a35aaadbc61705a64ab2adac34304e956ce3b887b8ab63171ca2f55af8b8a17a2ad6c343065556ae05480ab0775) (ReplayFast.packedGroup 6 0x334253866b0929370e3e987db0f6d36fe40595e29b7b08bc20d4da38cd657da6c9c19d1aed35fe97b94510acd35f610e81ca9aef08740e64d758ff2523a6b8c921118a4b4247ac03f11e935a672d96171bc934de35a831a905f1b0cad647e38d861bba28cc03f23e20942276c4ed1be614646fb87e70faa157c2ed882f00a237bc08480330fc618cc2cf86a11c02369c34989351a6e20a425280708fc737bc41780330212112c28c95ef0fc6397c6e28e65020a16949568e251b1e1d34ae895071c5d1f8e08481211bee08440ff820701ea35a42448dfb08e6077c23a8d950fc639c26b4ce210abe56ec5bb881301d612a44978d830b4a179a6b1c5050de520be22585db105e024c6b1482fabde112c6bc8109105d2e1e16c95ce905f35dc2ed8d691afe20bc3498b869ad311e423a8d631afa586c6ba4b879aee08440ff855f1a6e129407a8b86983731b42518c728a3313b410881ff040e14646b881210212306c6f9844b01ea368c6de8dc31b0637146b4874d01d64a640ef8b1e9ae3366c6d28dea983713b40848c1b0b4a0a2c01f95ef1ae2112c71c8e2d1b160414ae84d719af204146b84c1b83fe081c09081dd042237046df8d83089607046b480f52c1a371228cc289051a306c6e044ed8bb6168c6c984ed1b9214641448dbf1b06024c01c81c10212041444c45199b92364c6f785a302120104082843911a6211c43982510a3137262ed8cb11ba6364c2d181090082041421c88d3108e21cc1288dc89ba713b41448d930b46176c6c1809300720424082843911a6211c6e4c1311b87156c0dd960b1b8513b66f5874d09da4a646d28d9b0082168c084843911a6211c6c981051b1253d47044dc39b06070c6e444ed9b2637ac6d28d9b020a04243a684ed03fe1f548da85a304f255bc1ca4d719ae257446b145199b0614646df44ed9bd613b402185a31b4a366c08493f689db360c2768dbc8a33070409844ed9bee38842d185db012600e408484391196205c2f485e70fee234c41588c911e2204c6c981050da2356c44f8d6900a256ecaad84472aee19ac0b3816909da523c066895d12ca218449485190d7212ea6c9d5ef1c0936063fc938496fb34dc2528b8692db142caeb8de08fc7070cb0644598476252c941896c8213042422084592bde2df401f85a50fc6135c44f8e270512540a3f1c4592bde2df401f85a50212388410687e31ba638e42698e3b113e387c144825110d6205c6e1871f1b260d5c2f38e370d861a4c6c04dc390d6205c2d28e210bd1364e02e8e210aba141c04585e71c6e09d434985891b03558c71e489f8aba1d340ca850688b304246f98b7d007e169408481211bee38842ae855b0abe13849728dd7085e49d426392911c3a03fc011801d0b121ab42c784711cb6227c18d833104ea09e4a75871f0a0e11640458d8088b3169411d842500a2485443488131022248c22c95ba913f53f444f4b7d82122df46e084e11b992df65be95ef1b8d2df608484d71b8111062ed84508213112c0908df7042207fc2af85db1b2611cc73b81092bde11e441780f5088238ac6c18dc31b962df46e24441824239dc6b48d631aea36046bf8d770476169416c952f2bb104260908e7708e611046b48d6308f235fc16c81088883048473b8473042207fc7158d831b86371c07a84411b8938ae2d2828b1c56556c412886b242938ae1458e298b4a38840b2825110d6205ca9e85e89b2739647348d9309a6371c6bc8e5f0b4a0a2c01a80511c5201cc0b2816b1c56389a714c8231056204c49b95bb1b4e122473584751cad364e7348dc91afa398c2d2828b006a38a441589371b4e364a714cd7d00a238a497d80729cd3550473984d91cd1550626f84d31cdd39662ae855b0abe57bc26392910046163c2388e5909be37346c08e5b2a82399a72ccdc91afa398c72c954185161224aa09585ab76555e46d88709c5338a46be954b8066552a5bec0eb09121a4c5be4d93842207fc6be8e691ce211d46c98e591cc603d4220554d804611c2a9ec71f25a953ce1ef87baa7e304440a052fb82ca38aa956c28b0b4a53cc0059556a4270d0c37b520d919210e28e4c4d90dc5392e00e832a9c571574711c74d0a0d38862e28df69c23010421c88c901fa040c18d949b179137be2ed8cb09bc753941284ddb851209426eac121196136c63ea855d0fc61d5c2834daf851655026d6c5b92a9936963a6850e9b470a2c6b74d3f9a6a151c69f4d9d8086540a6b2c92f102648926aac23f0b3e54f26a6cd55185932c60498d8895d7042c35d9584896b133cacc40939b72024c7068aeb1aca12d46d78d4d196257c47354d4d8b8a3932658d6171a9a00ec6588d7f10ba0a2c4328871105201c40758e649963156c2af823b0b4a585c6a68d9d196218442388023002600ec6d1824f10e221ac41988172a8e179c2548e649b470a247158d9f831204fa6ced6171a9a00ec2d2882d10d2093c4328279051209fc6bf8e2b1baa062497380e92a8d32c6214888112464ab435d86b3072e386cb098e74896b12d46cd4caf868609ba25acd650126585c5758d4d1c1a1f9c3ea86a305d212d4af88e04896b08ec2d28df70c2e171470084290aba156c349920d195e12d46584d558a7e35526b2c0931ac3585c6ed4d4d85b20b2c6f14aeb8126585c57582cb1bb52bae01d8e0d0b4a))) (q (ReplayFast.packedGroup 6 0x1fa43ed87e70fa65c9ab4ec7e90fce0c0c182969ca4071fa43f397172dae480ab96c0110026039ab95c62905815ca60538212ae4f4b3c13b57258a92597ab91c11302715c86015802927d24bb2b8fc20307795c761228247159e59d455a56fd83f25bf28d4d1a92991596eb2d89e0a3e714fc0ce91f2ae3710bca5c8afeae33089cb3657178c520afab8acbdf024e31329aac75f26a95c4e18183bca5f3049c97c54af8722494aa2ec2450486091ca2e484f909e52bab88c257295d5c3e1a0884f909e5242355c6ab017d5c3625e86ceae17089c252856cae1316242c7868aaacb051c3809564ae0f10bca498a4aae0b155c32b8dc2ae072f9c1e18c80ae030d5c1aa815d04e558761db961d07715bfe0d982c0adfb082407c56f38fb61f8419096f306b55bee432955729e15be60fb91b4adef051c99856f58cae1a92575c24115d55bce10083bcade3088caef56ef8c3e198ab76c243048e0d52b75cbc50e61173e2e7860e9baf1a146eb532f8fde1b5c397416d8a92049c2b3932f02d95ba60b094930d9a0d6ab73c26300c55b96130837f0541341e123842f0d9a166a4b0c3771a0e09844b053318446049c9988b9eadc709141219650acb359645d347358d821bca398c7350f8a1cc2b70c1ad03bd5b7e04582a2adbb087458d56db8aa214d26bbcd770acd5b661ef87b8adaf028c16056d58a6e080427f56c18446051cb6056d38dae31329cdd39b29915b463f993a0ad9f320c1b78ba6ad9b041428c56cb8bfa5afa996d35326595b260d685530a695b1e2aa93baaacb559439756c5874e0afab61c023003a039ab60d3310acd5afe32986a4ad7b05841ad4795a7361e52b5dc14f09e95ae6600812719e55966b2c8be6ad6f098414e56b586f61d5a6bbd2611aed5ace3fe96a8a7870fe438493c3295d5ac63f985470ad15abe9d18c12ad5b12bc27a56ab8a960f44b2f56a9828e4e82b53c20106b50cfe0a3833e902b209440a56a58a6a14bc0d892bea483200492095d09cc31fe41118e60ad471ff42b656a18ffa1592b4fc261071d3986730949aad3b4f8c109569b8b8a54e28b2c05122ca55fab4cc70106d21ccab4bc1b7035e132aaedc92f10ea576ab4ac16106b15a4e0218250ad2306ec1f9568f8fb61f4cb46c3df0f7955c60219570abb71734aed5669823259a2b45c03b2a8e542c12745bf8eaa16fa42dc19d10b651620bad66b0a6905c60ba81e902e15a2625684e6ad0f1384acd4ceb99d612945ae4c5d98ce0d8c62e568580fa2c2c1b48b4ead0714e4242568180fa331c1b48bbe966b2cd42518b30acff1404378567d80c209d2927c221249d59ee36d835aacf306a40d983f0acef15443db5675836e0ef2b39c74d0729598e03096629a43129469056718442102e205966fab0e1cca68ac149028e3452b36c7012bbd4f8e10193e3061159ae0db81ad07e159a61d4832c9047208c03856678e02051c99d45bf8e9a16fab32c7f9044615b243cc87911b64892b31c34904e94ffe11493fea7c70eb405393e2acc30eb416140f3841203cab2fd30d247e57429ffc80127fe57428b2d16500e1597611a9252acb71da49a35659824e321ab2bcc8f00fa1b5c643565584c20d62061c3850de102fe38087328007030c00180beaca700dcb294ca9894a32a2b29c07124e225e2b28c0d90611593e181868aac9b08b407d4819812e2062b25c22d03b9592602084e10d6a4c7ab23c6b502060c72b22c03d015f02bc21b56418b8e179ab1ccc6b07a62f82adac1031a6d392e1a18e4b2b6958d63448e70ac3b029c160561b86060afa575c42915d520661208818ab531aecad455ddabde5772443c427110d51fe3ed947ea89b091ca264bcf85a62f3a91ec5952479394e2d08e529aff14ec6bf4b8780762e1a6c2c59f1b09583601e8436abbf1fbcaef55c5806257129d8c53d2761534e2d894d2a8771294a1d54eb8b4653aab05d49922314ce62539338a82f1fcca0b5227a9ba489a734c5cf1cd1278610e89e09ba7089c6e94d938a7e364a722c03b1c8957a601f82509ef3168c7bc55e3807a10e26d3c59f1b4d57662d491daa40f167c903550d85a254328c8c0e12321032611380c8a6cf150c9b34d198a863462922c3fb248946c63fc91b0abaf20349294e5982ba3962432c03510c956c614295b09d03010c74054cf8e26533aa5bc3cb296d52062a99480a82b086ca0a540f843a503a664c55119914f1e2a993c6a547108c951494b8476252aae8c8010811571e06d9336a367156c8d9559983ee080c07c5577848e0914ab7c3eb2a830fcc0d583bcaa07168c4bc53bf8b6213749df48f589b223d2a7ec5ad087153d621380972b8e2042a58d3e3057952968ea8140a7ef14ec986535188ce037c24d52fb808a062c09f52e58b46010c6ed52ad8b9e17443f552918a964d42941c22f29610cfe380833ea4eb0accaf25215835a14ca8f8c7e10fb61b3c9764e738ee639ca8e3c20103f2077a739c1ad097a154c2994e718c4e11c2734c61f0b66166a731c5530995396613383589c770a34a524e2f827e077a715c1030a3109762e3825c9c4b359c13e8d6c9c3b1b1c1964df38abe036c1094def844205ba4f0c53f0ad1277e4ef89e10b35379610d822504422c1a6f0c127176d375e340859a9ba7032c25491bd2515372640091c69b8b18ec3f88698892b) (q (ReplayFast.packedGroup 6 0x5f86300925aafbf200c3db53cb844e4f2abeec36f25a15f6e116964b0f6a077abecc25706815f5e2618536a147428c8d2d1a505120a0c7ed57d58c4611c2be9c137026a100c989821303525022be8d4d1005a4c4c02e830e8623090c18857cf844a5e6ab73c0772dcd5f36112840caf9705540cb57c9807e09448f7d1ef02555f1e1128730aaab16e4aaa8662af8b438c88284dd1f394e4666c8c870782333a7eccfd922f103c69c880f0af875e8c873911709c23e82be0c4dd21c95efe2be85870cc55ef625393eca147431c8518ff0ab1b3204ac68c8eacdf59bc20757bba1ce443426b8fa0af730f9c33087bea5130f8494457b784320f4c05a885a98d731ac16157b58c42198abd9c7db0f9e1a8abd8c7db0f9e17cc35157af8be217f492d57ad8fb61f3c35357ab8bf617bc92d57a982aa0e529f2c39506ad17fea13942f11d222522f9c5f30bfe496a276c4ed1c1910263ff93e5081104ce304812d90121aa2002c133000a04b2afcccf319b22d5cafc8ce498d7029c0f147518b66161c31087510c1d31860e181c71f292f865f08c6b07963182616c3c518595e9e181918a9823152429d8c10af17152429d8c28add33d3cb63c2cb211d23d62d788f490ab08a442a52358a7648d2b27c6292c9d5a562d8978a9637087c58d433f86d20cfab0dc71b2dd1215e33a8856a9eb18a4b0d4e458b563912a67c76f2d8d520638d969482b7056ca67546b8eee5202a24c3df28d54fce01894f4a34f0feca2451a5a0c609ec80050a384fe4152795d0c921763cfc7f885a91e564fcc9044f2b886e564401e8f2aa07f441c395910a9edf46947f391a705963d42765c27f20c9324e76590a31ede0b2c81f4c7d9926095c63e578595ee2bec2578aeea6ef05f410944079ff6566c871417382e64dac203518b80ba5e1a84cc2cb213136762d88d9c9fb3462c26b8fd8a5274a4cbc34f7f9efe5e147c14f7f89aa13847bf52e3838604c400680baa55716b402084e126ed3f867f092ab25c55e967a7827f1e655a86b5090d8af475e8c7d384db1f2d5e8e26f84dd21d95e867fd910704fe417ab50cff304fe415a851cecb2145158e3fe85632d415e7e2ea8270a6cb1ff49b28698aec75d8cbb3579da926141ab27c5d52c9d40868108ece9d973b2c79782d31fd941f62d28051244141366198b9906de30f27f3d1a5059a469a78bd1191d8b3b8414590029d733ae483e904d04fa3c5a75ccfe71d7209fc7624fe785163f9abcdd3932ec74dccbb153fd81424ff2bccc39917d15e5e0b08506af2b3ca47bb81c31ffd5e4e26d931ea6ef4ddc21b534180ae4d02bc8c24505cd5e3e2d6904e9fcf3f9c142904c9f673ebc7db84d51f655e361438ebc9fcb041426b8bc89d8716bc88e4ea19fca3afc75b8ea105063a9a75fcebf051209ec7614ebf9d7e3bc27f2d021051a0a041438fe4a04341bc7ef8285204141be145827d20dd5e2e2d485a320995e262d285ab0b6245dabc3c5d504e53afe13f8ebea593171c8a4c27f2a713be601b931e9deb4b242d785b121d93a7e74f84e109ae452274fd13f09b244ea749cef51d263a6c26a8e9e9deb3bd427084d71e213bd677c84d91de95e1626b9046af071a4c77053278d6a1b92779d0711dbe3bcc7515071a0e24c9c7ed5071851609f483150299dbe0a247514fe1a5c6136427090e49de70a2c13f8ebc9d831acc3724ea99fc23bcc754827f1d813f868389029050a3f82838c27d051641c2bc0c8dd08b93dee8178f7b09b240dabbfcee11d460b34763577da0aa3b3c13e8ff0aef74424765c2cd211531e6145922098bb317463c4bc786c62f1a745ce8b1d963ae2bbcc3032e55488601a922104a15dde02084e1263d5dd6028804f20b54ee616c93b8ae9b1b34ba654ef89b253baa8dc0950596546abb9c5ab04a15dc67fd82d91e91463e8c7976aaedf42141668ff4aedb3fdc1669086a31f463c84882c920055dae84190db059a3fcabb4c3691a1155961b495648e631fec398840e9fa3522c2634fbd9fa213547de4d7d833a14fc6be57678ffe103abb2cf4f0e563d4a19ec7010679569608195a4aec71ffc34c52aba5563e7a9b7c7fd26dd5d8601d9538aebf08a4a02c80128095a2e165968aadff4bc4b7f92c4a4fb503c93e8890ae8316e43f147e78fd21f9c31482c52e82028c109558781160a6a9ecc6d70a8e4f62398d5870e615d7619083ecaeb7196cb995759848a0b92babc6db29255d5602b825e817f176c05f574f87ce1f6c3e985572e9d4c9637d86fd26494d262a69348a52f1fbc94b51a9a3522242ba9c2a306920a7a58dc221042e2c6aba8c2290ad95d3e33087bcae9b0474265574b80fa2d4c1b78b0aaae32d4c03e8363169d102e380836308152c4e2d89570961b2c4c586836f06d22d8a589cb7316260d845b3574996c20f4458c574789522efaa99d53300e55d1692981f906b12e0e35a8b82adab1f6c3f096d49aef066c6bb539b8a964e6aba1c35705260d6aba0c0a72e715cfeb558bdc99bb336c6668cdd25ee3362b9ec6c30655036e06d849a88171fec2055223806a488ab38c7fb2ce15cee114821d04462e52b9cc62905895cc62be97309a2f5c9c14f4c139a66304c1e58d16ae6f396491e573594ea01f41b789d681e707e40795733848a0ba2b97c1112e5d5cc62bf868aae5f035c2ca832aae4f) (ReplayFast.packedGroup 6 0x2d1e6548b4698df129463758c98f661212c63ccc7177e0d8466f5789804604fab4ac6c1099540d6bc49695206a167c81958c58dd21bac2cd58c387c24ad2ad9c8072b6563061f19402b17f01146cf58bd8e220d6ac5dc8093045527e312949eb1730b8ca38555d8b5a5572c5bc041086d453e2d685a3229d62d601e98b38b46171c05758b1900a1aa2c57cb2f06c62caac56c7d10fc21aa2b87c65905cd527e28682bf01460c3a9f2d49f1b39450602084dd1131336e10e853f0ad508c666d8087176e0224624807d06e208c466f85e1072a113c8a0823127ca337a66dc23119be4f940438bb7044601942808cdb19b205240b693dd17f151362ab8484a7cb128ca3d8cd684634c14c55825500fa03dc0328089010e31245db83710462330c0a387012e1d08c6c55807d01ee021c5db808918920dc41ca807f00ca08c44028ce300fa2edc11193052706036453a93e519b60524a48884d12324adc94b8bf8a7cb6224c0682bb289908c633f98ab00fa4c1412a938301b229d453993350d4e46bc2ed860b0be218942cd93e50e2a330c96991b104622eda9f2d3350cfe4e0cc55930501b2100c9f281ff01f14f962f891af0d4e18942cd860b0d8e03dcb7e938927ca4b4ac55c8090c0e4cd2c54c3671985629e32b88052655239e37f8149094e19ac066849311ce13d2b3ec1552cf92116422800492ff25fc80182d51ea15af638d96bcb14b148cba6557baaf656dac51d11d1ea60b4c84944b780a210a44098811096e53c2c50c5290371627e13a91d100be467aab4d56910e16276130830e81e308941e680b501e1559e0a39567067d626e1c194c0839b066c1e581cc90b7151442d5829901660a2c06d75712090af615e80df301962662bf858f0de9625e3bf83eab12b0b2ca9358938d821bd2af1c4db2bc5624616a959aa9ff00f42d494ff24115436a86888110d24822ac0c3332b01096e07e823d0d6a040c491881104b634dabf3c233032a494a67dc8c311d2129c33580cd19f623044a497e70c661202a18c55d2861623e09e97c2b11b129cbcd588b900a182c351583b845e60eac44c1610e3624141ad82610729545e35981052a2d40268ea813f028205ec80455d58b5e5752635d19d233208aca428c6a95c74204853839921712b365668a2506da2b8a158c0450561621e1fc814710c162162b484e911ef23dc48b57bd819a5ef2c41c71528a30e541ac45218ad65144290588188d25a92c3fc4a520bd61f64068418b0f71294a07587987c655aac3bd7bf267d61d6406965cb0d70af415f802330d561cebcf91d10d5161c62be85890de960c64059830ae530af40519728b0df09ec13e8eceaf1b5e3482a47678a3e14743b3845cabeb19b43fe93cb095257d2a1cc7fd279612a4a1c40b3843202cac36c525098954be2d5952e9f673a7c7d9586b8b0e163c1969700b0d35b4c62b5867ae9a524ac32c4af2955603e085980eab47042cad1980eb0c71f848c58358b0c31824352585f8bee180c2cd585d952a02eac2dc47d2faa1212c2cc1db05dd615e2d485a30b5a4632bc7c5a32f1d02e601d82532a1602e23efc03d0fbe000aa97c03b05b254bac2ac5870afe183ac29c4892f0161462c685850c1d0c461228310aedf1c441ab509da88e07727b1d76f213a40d41658f62b09f00e40e080c0b09b16ac6e78e44b0970b8ca8c584990121a9ac23c35f04ae4152630cc611e3a07147a05845847e02544085341847a4d0254cca9912f15e06bc09590b0871354af189571d81378e2d78de31d811e563f98794a257041426c8fad8d6612ea7d5d12b1f5a13547d5512b89c2135c89558418b4a0a2c432941f2b5d5d9e9e5923f2ecd60fe29d93f728a24bda669c54319a560f60fc92528f8b1f143e184af09ea147c48588fe8d0f100c34387eab0474bb435441b5836a608ac1dc3e1285160e628086f2b06f202440286ecb06b60742835833846a105ac0ed81d093d60c61bd8dbcb05f1afc3609214b05706dc5d284c9305560b60db982b8ef60ee2c14c3870466106ac13c77b278d52f649c94bcb02f10b42dc9816b04b181c3545823836200b2c10c4690aa2193423d581f8932126c3f0981d841213fac0dc2030a6d60663b785369977126424d87db197554bea979208974b06dc5d2452f8aa214ba3bbc7730eee166a389c5d10e26166ac0bc6230b3523be47788d8b02b15d431e581391da237a18cc6b50631604614495e88563044c016409d91020274158819f1021603e35d831aaf73155cbdc556b900e1062a2fc5c7009e2324ab5887528bd49061149240b01b5c5caa1849cb0171ba43758dd6ac4b100438887ea8bf7087c0359624826719fc09945ef8bf617bc2cd4f1b9e3609daa2dc3af28b55fe633f91df2ff20c2ac04c6c70651539e2d794e6b00f2a74c018a80b00b006c06e827523bd600e36b807cb0031b2436287eaafff1c4c3f586c909fd40be268902ea087135482157fd89b613847c057fb901a4cd2bfcc0dd05855fde2e98274afeb23bc46657f38d7e1af43f557f18ebe15043c7440d844a0f3c20657ef901248729aec0d326b933a62ae855b0abe339c67484af19c95fb633a82570d6d5fae386870b0b355f961b597e4afd3182ca0657e78cd6129c34c537b844a4dec07757e580d652449b592d0afc7202cb2e57e18bea5f829e5c7fd2795))))) (q (q (q (ReplayFast.packedGroup 6 0x48b420b806526d935d65d28ac88e5f1fe4217872f1aea4b6638092d8b27b10bc52d949314c52bd657a949315596236335988cb2773fc458990ba8f8303143e059398ffe1a6ac9bc5a52b5164d6c858a60b2672bdca2589bab24319b4570591f87ea0fec18a8a58ad27081c3f54e5d94da524c54249598b625a4a450c5ad0d6a603c45089591cb964561ae831304aa0ccc50f990f8e220d52c77c31514c12376244960d11ba56e2219d621086558b60d583b48137026cb165419847600ec04b9418a95308ec2d586152952094aa89d8ef2a2564163f991f2b1fb26a4c75d34914f161ee0158019028160ee0a584a9248d606e4058418ac4f14f4b1358198cd629e2baac5b1049d5be62e69754a9931f643dc40f1844e2004a64856d123646ec07856d1900a5ae632b921ca5b32acca498af881e3532440082270856182c22880651b8a10b49ef80f125b2195c2ab847aa5b34b6457340f1885610b423f8657142603c452a54c9885610b42528dc515ce195c23f54b79b8a10ac53c84a513520224a29c60b08a1159e54e83bf042e101418a80270b2210b42178567174a0f5454482c114723f9e9d88d778c663f9a2b3ca710fe60efc10b8567122e255448a88af0d1a10846bb94c9112208fc16982aea86b0fe41fd8a5aa7cf533450c53678a5e009c215855730b54d2621680daa66710b42179818a6570f240f95243844e12a49b251e78a9608743f9933326cd37162169902862b0c5495c8a74979f6454c908a1290a73f8454045998112114218ad90b14ea645c29c89a9062a214c2cc89f914f22a4433584a7179e28748f3894d1b8a4a0c40595f70bc201f26e2ca9114f219ac51c8dc50aae2a728f3c539123a4a2a5e7c9a9152208bc29c85950b06164491894a1153a1bbc03e8701179e28e4331863b300e44725e7c7f1321629e43358bc114e2535c48a928a93a30f5cc7e4599866227e4406867f0b2208bcc1d91ab2bae5fe4a2985989397087ca1a4853862a29d442989cb13f22f3c4e84e8b869609d25e7ca6d06f2275a4e8c22f0b061644aeb98c30cc6165401580270b224ad41eb82c3065a3dbc51e88b713a1272e42988072462272c4fe823331d5214e429923113f1276e11794a090a7160c42981651352009c2c8842f13f22a7451c8a6d045e524c4b08a8525b6287403589db00fa0decc1895d707ae198c54882c30c763a2a4edc06b043e10ac3f783710882479a429c9a932161654015842f17820cb4536949312c263d454e8a79150a287403e814900d60dc425296d0862b29d4c8b89a926564f9c5e0831510a629b42ca802b065a642c217949312c263d4c82821914f229c45428a1d00fa03341fb819b02920dc467a4853862a4f9c5e089a932162a74538814707f208640cd83cb14f2033440e885326922a0218ac9a932160c544bac0cd14f10c569f38bc1135214e418a89d70b2a00ac1968a6d116f08cc1bc81552d720d5a18acbc1062a066c538431597820864c8588b71242275c6df8315029e606cc3d8a78862b0fe440e81f510a622d45388a9d12ea0fe4c8582f108421d841e581cd112252dc18a8a7900fa1fbc380990f248625dc3388bce916f0fe41988bc10432165401085830b22162c21788b710c205140a796f904ea606cc8e89db13be224427f82a50fc20c2ac8ec5031509606e4f5850315f15be64eb842f15261f4427f8a84a7cf28e44d4990b14f202d42528f4893cb27945d289da90b72a7454487f10c760f4c42d532b94ea645cc9989a9147202d40dd932b321664947a45359a6b2364a995c0270b224cacaeb987d03f60f641619360a657201c2ca802b004e1644c0d896106565be4161932b26c21ed49f3581b900e009c2c8842d085e647c8da83d90f420b0cc8e981b26c1647e33f840303f607fcc8f91df0fd60d2c2cc5933885610b4330847eb26326aca4989bab25f1fe42b2592d8a9214ec4cb9381137d2c063fc87fd160164ae113936eb25308bc1f292c0a6574cac14a97f8b24f16542c186f4b24b12942548ae0b2471f3c8da59218a7e2bfac8fc0270b221f6c3b882c3233d64760158021004e16442c597f9058606e413a936103f60844104925306960c1ac8dc66b26dd646683f8f3d05963fbab7cc80707b25be49625917885610b423e59158a9614f450659138a96151c504591185660baac87c3cb299114be216842f0ede14bac86c5532701642e344842d01ca1272c84c60708a1641e4d4990580d62872c81c67d09314e060d69380b20333fc9ca94268f8310b406580cd0f8163fe2178147029263eac7ed1952631610e2d69842b1f72a9ca498ae88f832b543e08a60b1f3584436d8119028563de1bd8418b1eb0dec388835703f24952c79c6c9098963c61159484b1df0f44a7b5513aa2653dac76c233101a63ae1bc9252adc308acb7058e9878a4f62c73ce6303bd63963f5852b31b9638e3d4879d0fd5638617183f2b1bf08d492a57f5afea12aac6ed80109950ec6b3583b111054c861ed9320b1b70de497558d9878a5322c6bc0a908e1635631683af0589634e30f86210fd563460a383692921624e2dc9892b19f12a459058cd8cbe193c2cd58cb8ab2616ab5cc7d124a53476b5c8bbe8a5b149c296847c9953309469596ab1aa130b629185589827187c312888a9817304c6168c0b07a23472616c3c31859) (q (ReplayFast.packedGroup 6 0x4d1cb5d496b885e1fbcbf8897312d624744948701094a128c986936d14ea512cc999493156127ae4f599170aa6601c2ca85830dda10ac2179173085a458455984af00fa27765098dc513b9284e03e8a1313bb2b9c5528ad70922140c4ee4a13885a10bc9a4981f142626ea559c42d085e2b6c9a48dc5303e26fc509c4a92f0927ae4f285950b061bb403e842b085a10bc4f58ab315ea35fc36b8a132e36150c8b7915d095e122457c981f15cd35fe215842f22ea45cc2858a0d0a9a5c6a57ac5950b061bb41fb807d08562b2456086d70a8245d2559c5950b061bb41fb807d085610b42178ba519762b2455c86d722c127ae2ca85830dda0fdc215842d085e27ac8b08559174a2ae4550d3491b8a26bc2548ac493d70fdc03e842d085e1b5c5648ba50ab127962ca85830dda10b4c039100891b01f4216842f0a0e524cc0f89eb00fa1fbc24689d9155a088cbf8934f23c1123603e87ef07ee1c0424889dd13ca12349aa97f089231c0424849eb93d62acc3fc82232ac91c96215842d085e458c26a91808acb10ac2179117221a13548734521885e2afca498aa089ef1f643dd44b3b1b24d3c98643f79afe27e41fb991689230da4b7843f78a7201f424887ef0ec20fdc2a98521096615945318aa709ee19c418a8ad514c219d4496891d0ad2088c2818bba8acb14e42a984b30a4201f424887ef0ec20fdc21786d70e5e0c5453a822f0aca1be43808af509fe296c0d2814502ae52dc11194170ad20efc48c89152852213440e8ab1019648b439245658e5e0c542a98539246a159453286750cda2b6c6e28afaa46b1b5c3f7876107ee10ac216892912d61e3c319847e8acb1cbc18a842d085e1594c0f8ae9b29e648452f4991b0322a422b2c1a50e5e29d411785390ec237142b283bf2851159640686d70fde4f643c8822712e225cc4af891d11724cbc2b293af06ba122cb2e89b48e5f1d8411498e889ef0f141b1965e89671484259807d09221fbc3b083f714c62bb45748aa70ce2069456a84f7118624b433a8a61062a0f14c3d452180fa12443f7876107ee10bca49852114c62bb457481a50ce22b5427b88b5118624b433a8a61062a0f14ae8836d074a0d7451382a518a913de48e88a5117215a42b293af03d2122427b4671b2164d246e28a6113722bbc9e5866d268d1486217949309672a1403e9235151112466bf852100fa10bc5798a130922524c57c9235321a2bfa248d8fb0a422acc6bf8a132b7e01f496c8af307ee1fe4c9a8aff034a14ec91a8af92d7624544848929278a147c2488ae73216596a248c4b30c3214ec91a8af92d7624644af8991084210ac33a866b0ce212445348b05062a0f041b18a550e5e196c36c84d52416457ac7dc5211afe284cc8698fab26b14846bf990d142563ee2908aff156635fc50995bf00fa4b6457983f70ff214ec91a8af92d76245449089292cb6231418a987b86c65742b2dd65b14d15aee8f082230a0627aaadfc42d085e1d643b495bf15fd596e33a866d15ce37145824d7f9afe2a02981cad5269226e26bfc5950b061484376842b085e3f840dd987a8a4314bc2904b0194b229b412b8a1c95c310ac21686610905298e03e842f14c514862908657085610b423f452180fa2c042908aef15f648d457b8d7f085a10bcc0f8ae10cea299c2819367062a27a49818a0e9aff10bc91a8af729262ac438083f7085a596c507981f26cd14862908a88931f12bcb5d4521960201f429087252692263c335866d15aa297c91a853b062a2a941b1848e931f263c5404a638dfe1c04c7d498f96021484392898f09461da41fb807d0a76159448a8e5d125116662158598931f4d241fb807d15aa48d455287012cb64d9c50347258ed20fdc03e842d085e26e491a853b13764db4380872512522454c9784a3303e26d2392c66b0cda26d4c8589a08a4306943b483f700fa089c25493cb122a148437f8d7f0e4914869e5891500fa10bc2908ae929262a9c3808725925219ac336993515a914869e58915121212a4113877f0a76148428f84b332a2263c3928701125219ac3368ad73216298a392d3cb1236252448a84a9044e1084caa89290d3257dc37e86150bbe1c94905976728720c54c9e5951a796248448a8227085e6544caa89290df213fc0a2886101960334ca959558cd619b4ca9caa5321664f2ca8d3cb122a089c38089290cd619b4ca8831506c65d9aca8c42d085e607c52f594f8cd619d45334af5885e1bfc3808af4aea312a434c54598fe60f3c986934f28b13f26215842f22ce13848c14fc3885a10bc7e48fcd09123f0a6b8cd712ea14d362d18f790b8a4d32c94d92914e927863fc89e0b29b0d74ab54a5d87ee0fec52e573586ba64a4b9a52d9885e1bfc96c594b87ae58b2ca4d0811fe20b348645439844e50e2ca3c42d085e1d843af8a71174a2a2272ec42f0dfe1c0472e4def829237baa5bc5950b0616442c5842f0dfe1c044ef949313b1159e4fc94b70acd65161b8807cb28742047f882cb1e7d520e013859132860c541608a75077e16540158a3907920f4c53889f90356520c1da87cf06560de46de5943879e28e2206c7f3081a48fcb855941885a10bc49494d70ebe29745d28a64b27f1f44487593186da5aaa4f2c42d085e2792980c3cb26012a962178aa529262b5a9b6c42f326148b60f880c5046a) (ReplayFast.packedGroup 6 0x26a454880b510b50fde1eb8dbc86e70d740f4842f085a2e941b99493153a27e454491e715090dce2ca835d03d2160c37a802b02ca006409d8315004210ac2c5842f065609dc7c38a6d066627e47d581271f5107a62198a74829b05344fc81e909160dca0f4c3f714e1053603e87f9029a0dcc1fb81e9157a2e7c297891915822404220933106d261942904441829a0fdc0a381490a4107a6217842d174a01f40a684e706de110403e814d06de0fd40dd87f915da63fc0f491f312321f0442689b927b65242273c42f085a2e9403e87f9029a0c5427384410aca2bb4c7f8a6123e6032c0699302888301f43fc814d02ca10ac2178b9f1232257c99893a3028a019428384ff0df2110439944e786e629d41ec994c829b275c5408503150a01f41b9852f029a4d249b387f90a2e139c5444517973e27e2273c4af00fa1bfc1b9814d26924d9c215808708a2176c0158019123224044af84f50e6605141ae814125e505361fb8a7106e60534245c55715c2009c2c8943d05820c5424584e72e6a123a273ce090b220dcca1e83df18d5122e1b98a810a5e14ec544414d86e614bc0a6848b15da14fc504448b8a761524506414d86e614bc03e814d03d21fe48f08b9f044e265a0f4c07d15da2784504414d9502122c0a684af03d1122ec8e89d6829b05344eb443387b255aa0a6d91d029a07a61b9852f1511053624584331232240403e86ff09ea07ac48a89090a3a145c27086d90ff205340f4814509d6245c92f895f0856141c2ee87330bb6139c0c584508bbb01f4395842f0a0e1774227818b1fa517761ae802b00320504216842f1f9a3f0c74d819723d207ec075849b0392281a28bc6d100fa1fe448086ff09ea051427884eb12be23e41b9877f085610b421784e50a0e04847e4848909ce1ccc8b8835d089e065c0fd8233093629d44da992501e22b32273c6d1085610bc2ed872b08a206547d94433922a242448c890100fa1bfc27a81eb0a3e1d8c215842f137210cc8b384a9094a2bbc6e28ad488670dcc3bf85ad0865122e48a89091232240403e86ff09ea07ac28f87630a3a186c3fc84f112be108439685c50916263427385a30ce1139e2ca8583085610bc3799172891701f437f891912be1fe448084f10e5a171448a890909ea07ac28f87630a3a186c47c842109ce138c02085a3086e23244c3892286e70dcc2178517292601f42458a81153a151cc97891712aa601c3fc83f714e2651c28387910f1e0efca41863332210dce03e848b15022a742a3992f122a1fe4392837307ea1774ca38a590cea24a21b9c07d09162a0454e8547325e24644af83731cba4cba1b9c07d09162a0454e8547325e24644af98070ff216542c186ed0bba1cb41b99311143a0a0c83c43738a2e177453a842f292609e41b994cd0a0d177672e807c86e710bc28b949306621774ae583728bbb01f43fc848b15022a742a3992f1232257cc03872d0e4a121c5748517066224544729269123a16542c186ed085a10bc45588ad10ea23542ee8ba50bbe650449680d3285e215c3af95292df20bfa2efc42f07f639b453284af327917761fb807d0842262c52e8ac5125a177c2ee875d0eb6249228bc3f714e201f42458a81153a151cc97891912be24743fc87250a2e0fe43808491265e0d8c1b3831514ea1bf4ca3892c8dfb19d4ca793e713a5145e217842d174a01f42458a81153a151cc97891712aa601c3fc8aad0ebe5fc43c88633077e145c18a83cf322228f228bc5950b061bb4c03807d0ff22a74540848b0a8e64bc48b89552fe21d7c48a88e5123223e448e89210e4a0084210858b085e50d413b8a5b0cea034ca178857125a115c22a86f90dfe1bec37e8aa90a0613fc4ec81450446218428b81a109c6139c83d85a900824d02413c4af09ea07ac9ab47259502122c2ca85830dda0fdc03e842b085a10bc392916d2306133c41387ef138e2ae45d2992f15b6245c4aa847f0c665fc24e3c48b085610b42178dc509361264c0f82030cca1f6c29b978508fe18cc2b14827885a10bc5648ae7174a607c57f84af15f11c96540848b07ee01f4216842f0dae1b643928ac915ce2e94c8593491b8a126457f8a69138e2c14332853b2872374c11391c526c919c649196228acb0fd41fd98ee89170fdc03e842b085a10bc2458a63157a2bcc5d287ef15da1d7c3388ad50aca156423e4671b21619c41fd8a608acb10bc2168ba515da14f421584a5094626e4577847f0c66196c524945914ea0f5ca25448b93d6209c26b89dd0aca122c4f285950b061bb41fb807d005610ac00c842d085e15645d28a0115422ae42448fc70276062c2818451157e176c37f8c58904f27742ca85830dda209a4eec48b00fa1b5c217842d07ee2b245d285590acb601c24585950b061bb44ee842f0aca461a4eec3f7085a10bc5e799131ae915964f585950b061bb426785648917645cc0385950b061bb4245812112d710bc2158fe0904f10bc888448d81d6209a245c9eb0b2a160c376842f091645fc73681bb0aa614e44f2842b085a3f547b9847f012e00f4319848d02ca062c78880eb00a2209a245c55313d627942ca85830dda01f426b848b156612bc4ee448b8a7210ac21684891c9e3f1c0ed847f22aa18cc2458aff094a128c4df8afb2896196c53a83cf149d122e2458515095e25ac96c8af90ff2))) (q (ReplayFast.packedGroup 6 0x10bcb2e816f0e9a14820b6c4330042162c13a816d260a009c007822925a222fc426887f0b222aa49c789d88b23003c2ca85830b22162c2ef89df2e22274a2efc00f288505b60a686070856009c0b6452f83d22ac4069813b001e10cc0138af713d21c240a794911092213445188bf0a5e0d0228bc0e90a2e009c96d452f84ae299c48983148a2f14bc28b814d0a0a10cc069813b001e2bdc4f48709029e5f94a4883151092299c45197d88a2f05340f4842b32122ac2069c14d0a0a00840f4858b04ea04ec5188a1f01a64b6c28b40d387f2003cae39305144a28640698433004e28a44e681490e1252441118a271092213447e881d1232263c0cc96b1145a4ccc51a413b829a141409d45dd801e0fd20b7c809070e597209dc0650a2e177429789e9029a088c21981e91a2a2bbc9a4800f005610ac00c842f08a21d243aa8e9f1f6605bc09d884d26ce2464b588b048bbb17744f4806b13851776032852e8a2f05342159909146107a60a681e90e9a009c00c802b027e25ac5404441805610ac00c842f027e3a4c54043f5900235c20f4c42f2926110457b802713d205241fa8a3103d2003c57788012fca4cc44e18a0f045a03e40a6820901b24c441fb444187ea009c0a6842b08824b6cc844441829a0fd4c5593112dfa0fda1fac1e9152203c60788441029903c6078800f091e14e4c9689b881e3145c0328dc5044a003c40080f100ce123c2a38ad483d3053453a880b062a07a4988983d07ed07a60f4860d029907a6151814d14ea202c38885950056113c3ab83f50b2a160c0f486f48b33196c17345678e12263a28bc14d08560856306845082db4b6c228400f801e009e282814c801f275c013800f06ba05342ca802b0b160cb40b68711042a0c5453a94ad2e0108561ae8595001e00ac196814d02da5dbc1048517004e088453882150a5e2a4210ac42d042a128c06d8a78842b50141e1964d13f105b6013814d02da52b410a452f829a10acc844517804e0d740a697e314ea0dac0448a1c886714040a64215842a29d20b6ca1d06ca29b2013c16506ba053401580210856162c00c842f004e05b42198215062a29d413b98c330f204ecc93851716023e1c54045178c1a0a82219c16d001e0d742198a7506d6145a290c13f10a5145e0a6859500560cb450e976f0c1a5d4a219c14d0b2a00ac1fac32d31e905b60b2802706ba00ac2158019085e05b453a9879027e649c429416d801e10cc0a6835d0b2a00ac216836114da05b412a83f509360824196976e82db05342ca802b02d90fd60a6850107ea26bc4d089bb137226d47c5935d307e265c44a89bf2702247429c930c87eb059496d8065044220040338ad50a2e297c574992507e9019e06684a500cd10ce0b292db001e0d7418a8361086629b2273cffb29d6438a219c14d0b2a00ac130816d865a643a013c00f02ca0d7401385910586139c96d816d062a315410ac36114d905b60a684e7001e0d742198a751016494c10a81fb045e01940138591058605940a6802b003210b4280813b093605b4297852114c226e455e8565816a0a9c79c452f93ea28044cb8a07054e12948454521885a049c7cc8f9b1e3a3e7424480b5136905b64cf8a4b149227cc5238149094a05b2219c14d02ca139c96d860d0866003c013859105860d74217829d233614bc2908a412e0e2924c1f8f8b149e27cc9c091b30a7229541e292e08a43059496d852114c20a9c55e4521844215944d785211ff60b24a02456584420f0415389a10a425012297c14d0e3e10ac84390851fd253ac8474521885a10bc25484a50a2e64945338ac50936126442a82030fb614dc57d45179b8a03c455c83c52055139e1ae814d09ce183415144e7829a1404219800f004e1644161842f1446266c50b8a29144e139cc858315144a4c24c1f840d13de28b48d98a3489cf288c0a6859500564c4450c82a720a26454196907e886705941ae814d04f20dac1b292db062a29d4988880b24a607e411783f7135627f451e9465084361bcbc643f5918e4e5435b43738fb61eea007c37306c229b41b9836b001e28744d481a38a2e0532007c43306e60dac110835d09ce003c243814d0e222874a038a9113221ffc25381a1129a1a6c2ed81a300ca019e07791bb00cd068eb72814c834324749e5400f89ce10cc1b98a59100210bc2168ba529262a140a48a8907ea06740d081a313f2003ca13889500d32474b85400f872e0a94a1e800f00cf246cb85400f953a19d44c38421237650ec20684a5253e231c442806700d2003a1fac22107ea207448a970a89cf10cc1ae84e714b229e40a6852104120fdc12a852f112a24746e293cb152114be21682fd0cca1262290c42d0935139ec858a78886710ccc85897506e60d841b5814d09ce287c4d585178c1a1662273c14d06e60dac219835d143a0984306829c886710cc0658a58888318242cc44339352296406998ea86e70d740a68a7510160dcc20c43f78e220d621b9c35d14ea053440583f706e62824217842d174a29d41ae81e9029a202c1fb837307aa1104219448b8fe615a2220c42f085a2e94a49814d14ea07a44058315153a2a2452c8a850292494cc8f823513521fcc06591f288670efc4fc8aa706ca10cc50e8a9d151228e411a85450ace26a43838a908867085c1ae814d06ca287451c94ad2bae) (q (ReplayFast.packedGroup 6 0x280a19dc33b03e90e8e1d185cb0749166630695e0876b23849fe433fa37a15aa173c6bb113656a20ccc2470486213a0a5c5850b26052ca2597590cc628dc122918e8297006412385850b2609140a58699153606641738aaf067e652c54f83b50cc628ec31d83c9054e426a1dac247048a0cfcca5801905e20094aba433f953606640a5869905ce5d644fd85850b2609143318a3b07a65daa173c699285616644fd86fd147506660a5833f30fa2a6c54687f1003219b44d280cb044e12a420c880b00fa0664c4d89d483330664173433f9536052c00c83fb07060e143ac866d0fe2269403e89d501961c0410f819914de1d841da87cd12ee224c4549295073a0cfa1dac0190cda032c10f83fb2ccd066600c83fb048e09141db81990769216ebac8a368eb32a34a15859913ee28dc37ec3d30ce11a66123824306ee0d541a987d103f2106a0ccc7590332599a1cfc3853035052e00c839f0b32052c34c89c51606089c25487fd248e4f2a34cc39f0b322a341cf814b134a00643f982270952491c945940f296614e400c80cb0cda091417686330d32469c4a6883b13961bf442989fb0f822722429c22f28811bf655587c113c5052e1cf8599058e00641228999145e28cc113866d0952052c51086fd13da08bc429941b26c9214e29c853d288228aa37ec761048a0f2ca0d9290829712a44c28019048e08e4122994b0296503c4f6439f87fa00642c285930486091437e8663231e2854529899d14a21fcc06582270cda12a4923928b281e52cc29c89f1149a08bc95a855b035a0e7c0f091ad1de5213e1bd990e8f83091c12198da8dfb286c51b87c10dfa2a6a3e0c80d0f811bf61e989f7048e0914ca586fc8b970aac2e54291803201f45468a6b0bc2095c922887d05211f0600f8243002e4c5c7f99057011a09f47684599848a16623adc23325811c9651b8a6f078e27da37eca3714de0f2454d43a184863bca1cfc5db30a21a6c1c3894d139e20ec4e543398fa607ec9294311848a3dba173d665123221fc490891507f21c0419f988714de0e84494401994ae0064b71875b073e129442489c08033295c00c96e313490b462a389b6817f15244db40198032286c52b94d10fc251745358a5705a229cca68824504860c240fd87d3250a494c54994a106ba2a344ea807d0ffa521cb32806512320a7c4af80be85a303a400c8a570dfa090c122880105a20b9c39287c128de0c44a6883090fc21994062945d06722a8a392c2d1048e0914856839921150b9e1cb8405048a2124517884f077e0f1439282e71605213e12194d10fc2517455793ff06ba0d8414d808b13cd0b4652b82d1048e090c12294d1250a0c243ed971f15850e7e37e8243048a4a1456f42d190021bf412382d1129e51bc1888ab700562b6429f853d140a512457243118a7233ea168c6fd077e0c4455b82d12eb228fa168c245073e4ce416882d71fd90e7e12282cf05aa3fb219cc3f9048e090c12287ff044a42b4845905f073a0cde1cf833706724cea424c243048a4a1200cca57048609149428a570dfa5b8c00c875b1382129456f401994ae09141218279002e5e84c2880191b7e4c8c92b401994ae53443f0945d048a090c18480c52dc600644e08ad1155e20041af925700ca4dea00cc7fd04865e842ed8a57048a0c2406296e324ae3fec82f806504f600649bd8a728033295c37e89b3003226c23adca570dfa12a43ad47c18192253c3adc4a313651cce5218ad307922ad2392ca5115a20f045614311848e09141da83b704061f6c1884709844a623237ec0e50d120c4236cd0991eb519c6122947682e301ac0b845df8c665cca2eec607261d1656123824507ba4bc22c8c5970b0a1bd22c5c247048a0f6cb16458387c60914b8742e78cc20b9a297c3b503ee648c1db402b836e00aa290c31f0779145e2e9829725a5006611484a30cd60062220c7390e8a1faa219d20f086d10be26e84d7228910b62e385a504fe17a2215c5b10b46400218ac4a916ad07a64a5803f23dd068e38685d882db003c3ba87790bdd053e630930a829b19f4096413b8796338a078cf5b22ae070c7dc402b848e09143bd83bc804f19f44049824804333dc1e88bfc80331ffc9be400f803229d4007842b085a123c29c847c80332a040a6850513ae006413c80210ffa0534405843301e2003c5428a3902924cc44fc9289045e0f84c83802708350066078814d0a0a003c2ca802b0b0610ac00c842f143a04fc51c83851f6661e437a40f182762874078816d00d6053c21980210ffa05b40b2800f0b2a00ac2c1842b003210bc5428a81027e63f40a493311f66128c4fc86f50bba64a20a7c14d01e20194215875508a103c609d80f1062a4c4453a816d004210cc0a784a3095263f2078c16d0446008400785dd25a25d9c25188bf0866498c078416d829a14144eb413b834626a409d8315004250e452c413b83460534282816d027617720b6c1a30442008400797671351053e010800f029a1ff4b5493a1028a0524554837b07ed04ee01084a9132503c656b93491375009e0a683870e9a4b6c22040219522009c0f480210b1604ec13b814d0c1a03c453a8385053904ee099814c81a71d5477940278a2e034c09d81e9001e14bc219816d062a29d429089ab004e26ec4d08993029e095c4274521829a2024015842b0032) (ReplayFast.packedGroup 6 0xb842b580b5282246ec48d940f0b062adc43e99008b07052c01583d915f915ae51f802b14990b8651b82d1844e052c1df8019016a4d64a0840bf934a02fc1638069151a0b842c182d113ed0b8603482e12c32052a170c0bf151a1964b9942d184722a6c4c49412817f0b44034814b077e00644ca89b3133a08740cd82a7284e2254447891d116250043e180bf0ad50b46034839700320b444fb887d146e02d4c8042d1803209145028565148901a60a58019048a0b441f083d707ca01a452993bd158d01a616889a502960f5c1f08a6f0032091403493bd148901a600c8069112a216ca1340698fe601a2168ca8d02960efc00c82e1136626c4a37894f118623a4a1784530b920b444e245c9829600641ef83e7299e26b44ce885513790b862e482e10bff052c1df975e85c3052c1df801915962b4c1ef83e7156a290c15385ff284e114c44794cf11620b8456745c982960efcbaf822702960efc00c8acb0b922ad41ed802b14862b3ca5993b1122a246c93491bb284e0b4c67f45c9872e1dfc446423f803219d44fb82191536052c1df83fb07e60fb453982c7072e00ac3fa9415150e230c45d88bd0ebe1514a0588b911d249a449489550f22169c9e78857284e1724357823e942b0a7c50a44c38ee6130c90a4a698aa606b48dc46f58b6a1bd2533c5b30cc529962a9846b08f9298e30085f50b3529862a297b694bf1ff49cc4a5d940e077a52dca2b03bd2966055862f0581295e1158c5f03b92956071802c94a3089c9ec4a4f877a084c180924a8da712a411386d2949716d4360874b0de50006000800b025d2926a9a8958948f55b422244bb820a12ea520c5ad251921e63f087d30ead17b602494e88bd721e4b7c456f8bda15bc2f5400f801e62ea51ec00f318928ee00798cc8563003c1584a39801e617a3bbc00f0eed1c4e0078712946b003c83a41b5801e06d2519c00f213928c60079822945f003cbe84a2d801e5ec2515c00f288d17ce00785f29453003cbf04a27801e5eaa512c00f2fd5288e00797d29443003c54b4a1f801e602a50ec00f2f5d17be00785ee9433003c6eb4a17801e47c2509c00f1cd1035e00780d6941f003ca044a0d801e4aba504c00f28fd281e00793789403003c97649fd801e48a241cc00f107127ee007927e93f3003c91549f5801e496a4f9c00f23b127be00791b682a3003c0a8415f801e057a016c00f0059166e007859a93db566405646c98d92149426645718f1215c24f2c2431de627942258ff493cb27a4802857b04863bcc0a584e109b63ddc7ff818b2c5515ee1218ef3214600a400b857b113a367c7bb489d93d2090c77990a304f200a400f801713da27bc4f2827f0312446c04681390b5e03a40dd889d1e9d27be4f682431de6428c13c8029003e005c8318f850b4a0624046813901d206ec799889d812a0b2c05c457b93d2090c7798019048e08e4122844b0af6095c7ed906320a64144833905b20b21ad4212959b05524d322bdc2431de6112c4f4824713de15ec8008fef200a22747fa49ef848e090c831905320ce416444ed5b519363de22bdc9ed13d2090c779844b1dea0064123823904b209fc859911b21e643a435a95b5084a566c44e82a90af527a612189e9214527b6121824513d7423c13f905093d3165c2c2958a93cb3ddc13f8fa293c7052c2ca83e713fd278601f86b529cd277e1b3807c8bbb20242ee49dd8846583401e9370912716a48f44173844205ca0f9c1f32712091c121889313b35af4283489383e64e24116889304f2276440694ae93b309144e7c39312f6650a44dc89b08fd07ce3ac889301ee4e2400b8607045a052c1df80190b2e00a42c282452b32273c1eb940d1aee199409f86f503be639c22585391fc22bc455d87f303e5275e299985a939f56649c48017045a00a44e78e2e93a714f454349cf8a72273c1ae848f14e5223644982c71119273e3038243214527363ed86a893970814b4948a3848e090c1c688a31369272612382433179262e10e898a938f19b4c9c48dd8b5223724e1c4052a25270601e843485030a04a2f49bf84525d9a4ddc5a51bb526e607096e6917f22fc75f49b7ad3a25d2492c597124926d6abb814a91c3165c4704521835e14824d7c0432ea926ae40598f693531b24c3649a19c4a36da4cfc76f2db5266e01d95d4933316b4af149978b625e3a4c9c5a5302106c60d897d69323003c17880192625263e1fc9666931b00e4971498b8fe64e6a4c3c03b2a3525d6314920292d70dbcb3849258e2a5cda489c2472e5d221e36095dc847f08fc44348e18e2a48f245fc28720dd22b6145907c9157085c94b48a981c6018a451c7d906b5226e242855308e110862108fdb1fe20a047514893aeb628da446c3eb02951d660a583e7048e512443e8758910b181c6e8487d803229bc42dc2a7146d1d6612182451fd2414413f827d211e113c763414b803209140a587592866216a427c1a51a051f3686a84cf21991cceacc94c28ce33ce41648f28829719c40a592310e651d66123824502964bc45374733848e09140a592f114de29cc1e0885a8e4b51bc93582fc8ce319c40a586612f2219c651b8247048a052c97887250ce11bf62ed85fa8d3319b43fe9295111a5d422e5c54b0a7a282a0a5c14b0ce2216a0a5ca9b10b60b1c0a58247048a0f3c1e987332c5a)))) (q (q (ReplayFast.packedGroup 6 0x29c046818f26ed01a61fe880d3001019e1ae987512f500ae0b595168053041426b84b8804f16c4021931c803f47fc5d24017848a090c00c81a5004e28dc00b8a6b04ae41447ed82cb1e65005e013823f034a09e412382432d7a005c1c087c125d605544514017804e28dc0d28019134a09e42cb82470052007c1218245002e02344ea806b1d9a3a8c7638ebd049221f415382a904b22bac01584cd1db5009e11f8a9b134a069413c8247003e090c00b802700ce29acb5e81990f822a0c03e808d13aa1fbc37e8ef280cf009c0d28019134a09e400f8243002e095c0338dbf011a27540358ebc80cf26940a58027034a006412b80cb04f2019c12189df20aa02fc209926e804f0b1c11f8a9b034a00644d280cb04f2019c0a583bf048629cc11287f52f9a230c45d926900d20fb453781bb020e0cc4c239245071a009c5464107915e08fc54d81a500322694065827907f6091c00f8243002e29ac083819f05e6535c37c835b028a05540fa808d13aa0e740358ecc833f08fc54d8761034a09e40a583bf003e091400b8fe9074a09ec13e819f21023b1c2c8808d0312424c0b281e91f1d041e121824714d649a454d89890032032c1fd85970b0a08e4122905120a61adc155839d0ce620740a28107139201f437790670d6a34dc36a886680d300ac2c58a8700d227da11fc1a5047e1d644fb423f847e069400c89a51312052c12382390486091451b831128ca02d42b287b104923ce47998f3d1ea60aa412b82590d6a219c18c41a5934a069450d80670296091419d8a3715360e8453983d907ca21f44fb80b51e710e861d087ff0ff62a3403e867d0c1262c21d0c405146e052c1df97cd118622ec42c88af074227dc1f480b50056364c54343a1946e00640a583df14de51d49e48a868677069454d823f8cc25cca0d2c9a514360e849ef823f0742019c16380190196121c0a583bf151a29cc33687f1044a4e4c46188bb118a22e493492950d6e0e8c1ed8a6f0ec20694543855308c6120431984a92f9d069600c83fb048e090c0d2892903ea0cec37c814506b629aa1d1c77f02960fb44fb8397005626049e78a86847f0e8450d814b077e0f5411f8a6f00fa1d845288a7c8743286c0a5801907420e8c22b83d7151a28dc43e863b0d31115e1d1877f02962a3451b83f113ee1fc431d802b14c22a1a1d0c3a108ae00ac4e94457b12e052a1d0ca1b08ae019c24a83a1096f118c43b93c6874329cc543822502960efca05863307424a9224ac14b0efe0fca22bc77f0b0a164c12286631ede28da22ad7a906b50e8ea278066874320343e7880513690cee19d8976866f1dbcb3b42e181160e3a168d6bd071d08fe1c2859883433feca6990e281671ff434d40698a8a052c1df85df2815019e4d28067094a29da033c14b077e00641fd80690cda1ff411f89a50196089c04e80672f9e4fb4a378725118622ec460883b24d225244639295138e00c4027861705a6167c2e382850c8624e449f893b110221d44148833102e56dcad880732a1e17a40cd83372acd027611380cb0ffa19b447588e52846225c41e8947252a0bf407780ed29b21a6c02780310c2e167c1428643127224fc4408875105220ccadb95b100e6543c0cd988680cf01a411f89a50166089c00c866d26fe12540d082d126de0064170845508ae109c065823900ce4a2c3698dd31b46245401880510b3e17144848643241624e43b1809d096e147a033c01905c2089c29f85110a26019c67f91bb12365a8a033c427044e006406587fd0cda052c1df83fb2bea5a8c033859f122a491c018805124d222bc494957b07460bf2170c457044e032c3fe866d252a640444a9269123a20ec4a38cdb01de536434d80310b3e55f2168c9a500d250e400c41a1934a01a411f80b326fe00643fe866d034222544a6929529b21a6c2cf94390523563c8e195288167052c00c8ae515960f8c1f283d9148a28140598ab6847f269403480190cda089c2ff936f047e18ec31980190a96032c36980650cda57dc2ed82270ffa503c92382432e66285211fc63b003219b406587fd047e0a449cf8019019619b41138291112a0bf494a86350c6e18ec3fe82430bb60b84475883d01de03b40328285009e0b4414f898485c30064065866d0522225417e92950c6a18dc31d87fd07f608e49bf8495084e028402b82e1050a0b4467f8dd3106e14f43c1892911c61c1438185ea85c3006444a929526fe028421380cb0cda0bf42e385db0c6a18dc3fe83fb04721b4c2a3853d0f0615eca9488e3125a237c37d893085a322d40a583bf00320fec11c8031050a55eca878761105a24b404e83a2852318d431d8227123a20ec47494b301de03b4018937f012e47b211fc14b140a2b2c1f08a44817f614400f8243002e0e848d29071214602341bc829080d301a405f89a505a2052c170856b047e0f54537423f95962ad42ca823e8ad7052c1df894f0a9614fc2a48abb0056165457e42e182960efc4ff89e300560f545088a030b96253a168c9a5017e01a4546814b077e091417082d113e2280c4ff894f0056172c508865719250b46113814b077e0064168856b016a50448dd891b1182503ca378ad3156a1dc4b8e42d182960efc29f82d1129e290a170c069134a02fc0a583bf048a089c17089f113fe00ac1ec8a0b1fce2842170c2270032) (q (ReplayFast.packedGroup 6 0x36e2106ca9523f907fe6ce8092834b00f498f40f580ba0a5c9e6409381ea024a05cc1c105aa02e2049c06f089e38340ff8e37012639042d08e211c66177c0d282071c12122471a961708ee377471e8d8b05a61a4c6aa94bc83ff38340498e4100de0194103855d0abe339c0ff872b1c3e06545dc822302924e348f041ff8abe38347108ce519d238e4af88da102120aac6e0409381ea024c6c541e9a39e2dea049c0f503fe0494049803903d107fe04b8095074507a6af780f51c7204140378e33024a13b402b889f1c3e383411e8429102221a44c98dc0824b113c03740f5889601ba068cb7b091258c446c406f9ade01bc6dc82871b3a03d471b8db900de0a1c6ce80f501a239042d7812501d6362a092d22100a238ca07ac0d11b7201bc1038e0908f211cc09280f50d6d04961ae8165089236c207acdb900de0a1c01a85af04a221c441494bf2ab621746c68e472a5e390a013c6b3004d0346068812101ea081c7048cb10f5e1d2437840f59b7201bc14380d101ea081c7048561024204942da874928d211fcb0b8d9d1bba38b471e8d8b2a1a385a092c2810126362a07ac03508923834714859881a307fc106806f06ba065c6dc824925aa38342768d9b0e3e3884155406f9b7237ac6b7806f1b12034428785b11bee014496a816501ea1bf46d440f581d647a2068c0350e3e1d54321406f9ade00d46f5806f01a238346cd8e210516063438192d481a31d54224850f1b4101be6f58d6f01a217fc6c5855f040e382423b8e35012e109c01a823b042207fc71b80f501d607a470687551c664b54028848902ca2ddc246806f024a20520f4c5a503d103460688d8b1b2a11247068d8d1b1e0a2c6d7941f1b4d03460688e3d0892383472686751cc9034601a855d24120b64438929d106603440dd800301820034095816500d6141c38f87551c1a3884a9c40d1a41221ac40b82071c12156c068844908e638342ac8e2105161dfc6c293c10c2a3952068c2071c12156c068920910da24f42d585852782377430a96171c691c0e38f95388dfb3f9472f95ef2c0e399caae8e1883d335cc6e081e918f11bee43588172afd1aee35d831c8dab160430746b79cce396c6cb952f1ce91a6e01a95388ceb03ac4564673806a4fba2ccce0d09da16646d746439c1a388414595388c1324c44a9448d840e382423b8e35012e123471b45ff840e11e470445eb8b121bca2efc423084a38ca2e5c1db19d9172616c8b128b33487c2cc45118b7214422ccc035009e09f4039459580224d2a2c9d6071c29164646a88f112d9162e07e980e8b0b0b34ac7439985de0ba415c83ec8273011409c42e787320b9a2c1c1c3228115ae2c393528acb010442245138082583c09845118c4a1ec41718662899b00eca7344b981d62a6224acc890a7a323a22bc5af264d0e8e71a96171bb90e0635986b50702371a1cec55d0ab6386caf58e6a8703581c6dd425984fe36e211cc5f90b35081e22b8207089208e42698cb0840f081cb4142398fba09643ea8539040e1ef41ce95ef04720e0471c84dd1b56369409e8e27031635e41d182819c1a13b41409502870312e41ce82392bde112c6bc8e5f1b2208440ff855b038603ac07a853b1641081e11c8511073a57bc24a82071c7211d472b8e5f09123922103c259073a1ec4af784951c6219842dc82390fba1f540ff820709ba36ac6d2841b099a0ee4a3483811b2113362ad853b0a9230445f683c118111256269849509731124658449589a6133c24a82590cc20e743d882390ab638b471a850b1b82362c16a81c717d9125612c8661073a1ec411c87dd040e585c23a83bb1bba38b46d08d8b2c260b3c0e397991c2d0e7612c85390fba1f542ae855b0abe1edc25c97d508ea008c2638495073a39bc2678e40873b13441ce44958faa1f7429c82590f6e12e42af84530c66195c10881ff0ab6133469a8d4b092a03e45c244cd84721f543ee853904b21edc32b84b908a614fc319821103fe157c60c8c25092a03e458f44b98472115c25c84cd0a26144628885430ac9133672d84d1099915962ad855f0a923072289c4890a26134472844cd9cae57c426645139ca21334af88e488a23156c2af853b183912e625c8e5f2be2399c266c4df1b3512e62688e66892b19ac25187fd26fe4974ba844578472156c678853f17f908e629c81ff040e08e40ef43fb894a347a19dc53d19e10aae01f9148849308340ff874925aa113c0cb423f80f200b211cc23f04720fec12c42398676092411c8259842207fc07c82ab1c01092629c8f6f2c2e120211cc24907ca0cecaf883bf0ab6157c319865708ae34d469482590472352a22bce051b72362428582cb1ac237ea11fc539047d0fee124853907f613442678449074239021fdc249074757c429c84491c72136c73783a18f6212121cec4db1c710e063a4809286770cec124855b0a8e14ec68083e719110cee2ad8cf10a7a33dc12483e7190d0c663a586f086230634179c75507290aae2af82ab0a7614f469d84a517150aae2ad855f0552129469f42a9970a151c5c642598ab6157cb0f8d34849314e40ff820703c508fe0ff82071baa077a11cc66b04525e6a0f4c0511bed069635986b51c72581c70b419f89961b043b587ba833325cc45c89711202209a0c7c6490ca6166a083c64d0cba289205fc0130036) (ReplayFast.packedGroup 6 0x63c45ec3eb064222f256bc4030616467c02f8ace95ab017c13a4a2f803628ba569c8030c852b4633f82f10032100c4048a2504b12b3e289827493ef16c44fb4acd89ba13848254acb89ba21f2564c87d09c23052310c621158f1dd42cd4a2f802228ba562d4310e2e166a561cb5316160d845a74ac18b1e0b0a528cb1f16d65aac5c547c7844e29443e395de957f0ebc1f544c18982141a55ec91910fe01f45e1949b19952aee29d85471a610aa6154853b0a7a2e2a55cc223161d1de63bc859a956f4fa41de877b09892ad62518b7695671ddcb864ab18a4658522c2c585257d2abe3d68258955b076411b4aaba8f65852554cc2d08fd2a9e55384dd09be44fa553d13d09c24532552c4db1f692a8e38c87150b352a86178801908060aec1d6815104252a7e40182f100321cec3438a3c953b18ac12c4a9bb112141a3a3c73b0e8e096254cc71d04b12a5ea4f830a952b1c6438a8a918c4a166a546c02302c52a261788019080618941818a0a950f09641de85df0e392a161d68a83814e1432540c3ad042529f63cf87ab04b129e63c8838f14ef1d043a9825894eb028c0734a7384560772538d315026129be512875694db05ec0c3821294d717644fa4a619412143252ec5d71d15282e505866294a709546b385df069e1fcc2cd4a4f90061ee2517c01d145d293610181fb03c129163ec87cf0ead290e275850694830a549744315862a33ca51fd639079a0f3c5f24a23877231a2477c8ef0955285640693169423058c1094325864a166a505ca2509d9281e3d186fc940b17140574a0385264d4a057c5a3015d27fe2d1964493f75c2450949f789ba4fe20bfc17f0322084a4f9c8050de117be515821289e7044401644f18ca619242f7800e83d7246448a8901121213c427987c703d6147a4f8c0590935278e5ab8b0b024e2c624efc9f50f6d27563bb893a93a740148d0911c938b31fc64189bd86c601f24d9cff91ffe3ff42c88f2893635dc488449ad82be13fa4d2c1b50a6526760fe820f01f126563e887e10d4d262608a8162849754941254831a20a43e44188f48930b348c1b08d0e93075db487a49778b5e57a24b8d497219125b649e88d892ab189441b495388da00b24a8c80d2fcd2536aa398451059251e7a48ffb0596422a49fc5df065524ee31584709063025c0e18039018220c400249398eee14d241fc76f037105b61ff816d04b1164608281c30072164441f81309263323c5f38c83326230c2494c1b30059246e07c9599023e035a486d12502063ed2475c159023d239662697191889238e1e0975e91bf07ec93c48c78802055410948bdaa820eda451d665247e5f7244bcd0d0c4a11fa42fc2bb036625448cf479380c2017c1094761823a1b34ad6431b89c200fca7e88cf128a232407e81030d6a225c22b951d06350c7614593fa80a716b401e86b5084a040c27091fd2aba223446488cf042e4c7c0de80fd128a56d418e86e5028e1d843f7879323522554c22805310bd12e601b84b8913f16848e048978b623e32447c4e127f52236270890d1e2a53f2440d5530d8260e243ec87d11023f5426d8fba9103133c2688fc090fb3ef47eb48778ee20f643dd48678cfa127425096d690bb039499b485b8ff25a648f298d090b3029c10948578e225ad2428c22f03560f5c0ee483da00a446c1458ee2906f0b8cb62482786065ce240ecc4500fa0d8c62440018002293a034c00100d102fe00080be902b000452e4441800211023fac00130111fce00098d28fd70004c7247dd800263723eac00131e11f0e00098e28f8300048044645800219123c8c0012b811e0e00097288d0f0004343476380023f423acc0012ffd1d460008e1c8e0b000451147038002600237ec0012fe51b1e0008f1a8d6f00043a8464380025892304c0012949060e00081828bff000495645df80021b1a2ccc00128e5164e00094848b0b0004a4545618002281a2afc0012359157600093a480b7000402d430780020c1a2adc0011305144e00092ce8a1f000491344ed800227ea246c00123d50e8e00091fa873b000491b4381800227ca140c00123a9096600087ea8427000410942499c7640a2103c1272ac907fe1b6848e824b000412187970f461934967859a8203168430486e2812704040de813080df1624362835b2e864d4a014c57508b90006000812519610006037844f03fe024c02082071c12383467088cd127a0004b0b8477005209fc04985a31c0236cc6c181091b9500a600082071c1211dc2298e01012601047068ce1119a24f42d184ed005239d46cb8d6902131a4c90240299c1a042401480930082383467088cf128a1cac72986b3049100a6049806f00520924a9e8165032a55742c98e268493081c704800108ee380404980411c1a338446588170b4638842f18a410d261ad41ce40298002114c04980411c1a3384467894511a6211c46488f10b4601bc03281050d6647dc7d68ec11fca00a410b93cf02922142108c57908b900066fd80011c1a07fc12c8d5b1c02024c0208e0d19c2233c4a288c911aa204c2d18e211bee13b408484891b9a11141c080090016015402986e508b6641428940019c02024c0208e0d19c2234c42388c911aa204c71081ff051209fc6fb810909121114004800b00aa014c000845b0a26085c0ce806f00ca357467a41ff83fe))) (q (ReplayFast.packedGroup 6 0x1ef24e5d74d00de132a3bec205139606ac3be4931926201f25fbcc83191e5aac5f34baf97ee32841b58bae97ef0db41b88baa97c752e42648b02971b095413885139ace144a1cec5870b1e1c741ce4af7884e52a20b9cc9502e513c65819721098d12ae84190d320ae433c05090d082df03dc6d284ab183a05bc33886252896052c163959909e216cc34f869d0be2166c57b855d180d13c6acc96fd271212ac60e816f0ce21894a2592cd058e2734c568af7147e301c1dc84f12f4e1aa44048b8d072625ec6b74b8d8686372c6b744f182de512c0a58c1d259a428c51184f128a20e4a511c321071512ae22784aa91db122486844aba71205bc60e95991a7e512c966868d01d2273422590d9219e17148698ff31e8200ec33882c7219a56446d180af1196415c14488ed2f4e35bc2558a7709120e4c868834314452bde9ee96d7256d27060a581e303ca0114515459189a6164248dd4a717c523be10080ad13dd20de01e985d13810f1e1e38bf88adf0f041e68bf683e70eec0d7893f076d05be60e82c71b6205bc12282470cae27340f983f12b320ef20f9d2cd03e6286a0b7cc1d0cae03dc5c688371b6215bc40482c707e262b499a807f183a13c42c486530c9208d492a88092cba05bc1fe82c70e9a2bdc65893b48adf4b345c68c1d106e13c42c48db110124cd46078649058e4edc11a816f0d1a4adc06a80592dae01fc01684c3089601fcb7e80e91b5611f4b15856f29f21b0c48d456f8856251c38f88ef1b52010421b88d3119621cc40b856f200225dc88d44c388ee130cbea48ef928e36e44778fe91fee346c7fc4ddb9dde452c145901e971b2e3407b4d279a4e2eec69796271a512e366d88837171a202499a8c1d0c92195c16396d71b192e3641b8c1d1b62195c03f865310120b1c1f983eb139a1aa495b89b517192f5e5eb853d17b5367e40498ad001e16e43ab48ef84fe23bc1658d9f1ecd23be85088ef213d284602d8a109baf15242a38be4906f20dc07b4dd5849252726e9c80d072259726e5cdcb00f9373638b85d89b970dc41b68bb687df02b451581b307dd2f0e33f918a906f4e2422596fd1b6262b4b5f92cd00fe2f0c41b867f231651441ad93b5048e035c1918a00906f2f0c03f96fd1b6262b44e692cd281a51441ca88369b8f3d4c6c7d0050596424a4ffcd9d1e5227fc80040539e92438c6fe910b21de3e7402990ac906f090c60e86490cae0b1c1ab8d8f04da20dc1f983eb16ee4ada5e1cdb1259a1a340338bc30cfe462c1c88dc497874b34b7e8c1d0cae36c4a0689cf178663826c7cc1d0cae4b341638d8f26a5371682a90c71fe2368c85d4dc19e92438c8858f9d215a25bc882416d944a05b26ddcffb20be09ec8604db9a0ba416c68d90509b6749dc7694db1889e03da6d5cf431fea0b2c8424da99f363e6468d8f8e97873074163822d27ba2f0a6d2c657183b30743524da38086171c6d14d9f9b3e3db26d1c27f015d36862be841c9b3f3cdc4778f689b3711c429484849b2f02a40da8470805700cc0154d95afea4a1a68dc4890956604c9fe4c179936603a477cb7b091223ba607c2352659028630e80a1091247345bd462d8c5a0afa603cd1b181e301c1e48c169b2725bc0294d918802166c55185df2e01362e24495b9302612aa60ec607058e03dc7b78d612dfa4b3460e80871b161f44406880528a203d46c7c0d91b1b4adc1f94d8ba43a1a9c07a87e10cf25b141ad4c1d858e03dc7b78517260a296460e4d89a1723fc416b90c89b07361c70782d91b6d207640e807d06da62a2607c3c1079e303a68dc3cd07a60f1c68d4d7f900a1ee26bcc60b05450aae7f9905721b23e542e382aa9aeb3fcc6ce90cc9ae737641648db69ae30b248454671a8ee19c416a82cf1fd126ce4d98f769a7f0b1ca8c8d3e9adf42e479f82d51fe135a6323865113ea2b7a6b0c97f1fe63d0416c90da9abb1c3c0b14d5b8c3a614a6aacff11a9b367485d4d3f9bb251e46c34d3b8b46167c8754d3786ae343c3e887e1235d34c62d58ec29a47378c22b90ae9a2b112423e4d0f95460d5a686caa327e9340e22788de9a03296423e4cff965223964728c5699f7029cb304cf585865fe42e9980499d32a8c1ad48978b1e225a673cc5f2f9630b2670c4e12bfd336e2a996e08c6308bcaeb420b8c62166a0cbc1fd0416065a665cc2d053532c62cd93e901ad31e68ff8b0298d716cc5824c618bfe494262cc07527d51de61de87750ef11bbe37e86ee985b174c3634c29979e0faa60ec44d08fd3046181829a981335342a5853d18512fb66e184ec979f0ffc12c8ac7873a2b1a540ca810f052f0ea388a852a3203541094b8dae42035a5bbc52101ad25d6a8c897514ed2c863d885b9160b1fcc3314af58c5a2bd2581c77b2ce91df63f9877c960320143514affa8e21894b6b80be94cb008c225874d0a0229942638a1695fb19743268aa295f71bf4a304af9b172251a57bca8528e220dcb6b8af50036008c109825902c613ec50b4975a8e225d4546c01b15192bd61d782be95e71c0c95f4af1832606340ef49cd8f9e273242bc80b10ad2bbe3c9826e95db1f641d5835a95d7144c3634aaf8f422aba573d53103f62b9a574d6a509892b9eb6b85870d8d2b962d297c895c319fc17880190806191c40286510f3e2b7e551825895b71f641d5835695b3) (q (ReplayFast.packedGroup 6 0x113c658865306ea005c4bd85c1901a170451849ff9b3601141ca8a2092f705bc1ba8cb10ca6005c4bd8a012f2e620a4bdc44f315a05bc65885d9031e1706b0d850682df32c46dc83751b3605bca388301266e32c42e0847706ea01740468047089e2734a6e98ad178609644048d9b1b7205bca38850d281a4b9cbea94b90fda09b41c9897b0b0743147f88f3f2176431c7c985a509ba36941d390a70206160a3f6d7d513fe063a2e0c37500ba0234023844f139a5374c568bc304b220243f68d9b1b7232c40b7947106021434a06825508fa127429c8a9b04ea0e4c4bd85c117512fae0fc81dc97533fc48608f3f217642fc85e9591012e122446497811026186430d84432786123c6844a9b901209b40c783211535081e10b8206824b197409241098b3e042234dc28b0d3500ae26c802a833315040cc409b884a026a519c14b14651c16115870495cf0a6462c456f8ade5c0a516c30115cd27ee34e89fa911b010444640938072024a037c6cd00dd0276254809c9093212451649fd95b227f2365cba91bd10eae36583aa973f0874958485f81ba217a43bc80710ed27963fc8b9e831f019c0c749b9894e4dfa44ec89d13c9054e0a989b8950b0b8c54241b18ee606c2033c067002d2b66b718016939f021403d8089002e00b2328c6510c8e0dd400b859a8a2709542894845884e506234ac7f70d291f7e2d187de8d6f0b64c26441d8c3e1ada0b7c375089e2f0c35488090fda50349738cb10cae27346dc8633139e11dc20e8463266e080c0fd8ad903be0eec338814f175e2fc40b78bea883b32c44e7847706ea0174046843f005e113c5e186a91012503497386571b72366cb6589cd108a37ac20e93610406547c4eb441d883a09ca6f5cbaf072a35067c990bb1fe25a1c86549ff897a141a422c671128e2b649b082730b1217041f981bb0dda37746d597c308560dd43468395328627fc422836b06e2350256cc20303f6077c1f949cf86ea0174046843f08fa00542278bc30d522024a068cb10cae36e44e7827329b616246fb8deb15b137de2838e63292537ae1f98670939f20244e78ad9975e0e546ad49cf9012195c4e68375002e19c44e7826d15b137767bb8f8f05963c724f5cdab1b3a5e9416589ea9ba725ec6e24db98cb632c26d8d07320f25ddc7c44da98272043c2af4d5b9fe23cfc85d90bd2182420485f80951ab5369685c8ff11e7e624485d4d9b80264ca26c6cff521d60b647a14d0f9eee3e9416c8f1c975f2ebc8264cb1889e1a92192c02d035f06bc19248dd9e7e430485d90bd2192237485f4ca39fee3fe47ed8ffb01423fa2105c375002e082a650c80d267902fe05180be93c343b48558ff513c23e5a648d1391f6213848a14c7d9b3611fa62cc755268923b686788ed21a53076687824306a527b601680d713d93056408920c9597134c565917298271a7434f85d31b212fa6190954297c31b34b4b86da94435bb4510432582960c941dd41198232084a1bac37501ed2536085894c9753359c13d8db686eb113c1ba4b7790121d5a564d3ff18912b1688d900520ce368c876432585720c941dc413b82763332105ca010415299605382c4946f3b74830827d1ffd285e60a8ac925fe21f2033d75b00cd28464e18be080c7057c031437586ea019a4e0d6cf00f926d650082589317181c35244b3958a0962033c06701ed0f2e1e5898a82df5254b5584b317d1019e044806702de30c24bad41f135d24c6200869f0c92063c55185df06b5244e33f979e80cf03dc043806687570eac194485b8f2609ca033c0f7089e5bd403380f682db17f42cd406790b605b4033807f00ea19fc13c918b0cf619e43f096fd276a0d6c06a8247005a0c8cb65859a90b75bf40b6867f04f2462c3f0885b00ce620c1ad82472d9628020b6c16d01ed22ae2838559097e524a0b6c44f01ee22aca06816d00ce16240b7885b114e09e449848a7ab3201d411689c12c96154c96e979c82db01fc4558587281a62b44e6885b00ce09e4453826d02d922aea0688ab04f24d4c0b780d9256e216c49848ab84f2216ca0683952145229ea2882091b191df60d6877c90b7181c352865701ee05bc03398ab0c0e202435498df04f2462c8d28c1d190505b64da83f307d64adcb6b8b7680cf09e4033816d1ba5019e453827902da019c5d4816f175632441c98ca10bb63fc442d827d2361229e13c816d1ba605b45d4827902de2eac64883931942304c8518ca304aa3164a4d8beb114e2474455416d8c0e2024354827902da428c4e686a5260a3694a2582352f423bcc28089750cae244c0b78a369227112c03f85010e9a369411a944b0cfa19ec33c87e92d96063c50b891307e24fa465883a91421244e8ff930502de1a3407492b701aa035c48984c31fc231f46dc4a178cf6063cb65807f0a021d34a25867d02de4c1434680e9142e13c41f892b714ca035c2618db918f6095e12b8c7e9b4b09e41c54cf58ee214325d4cda504f210146d4839302de2ea4609880504f2113cbbe96b930e5304e4028279314e61cc851416d9012090cc3993830cfe5fbc6099335235e05b467a4da99012101413c8607315661cc1c590a29b4b05bc5d4816f183931661168c5927ba09ba5d4c36b06be2ea264bc3cb192d346e37e8dd0992b0db403e4c1d991e321c2a3848e981f1dbc12c4c078fb6) (ReplayFast.packedGroup 6 0x1c7c43c8ef500a6126459a91a500ba023401783151fc2132495f84c70b1e16042a986630b120b1c96993532ede08248cf82e318de364c72488ea8557290c38f82ab2176430486390bd1cd6254c21584370b8a232c40b84a90bc50aae52188d70a02366c00787410e9a0e2c23e85390556014c59a849b093251ec104918b06b613247f08e1718ca26fc639405380a60b1c60542ab801e157c521850111ae1d343a9838b1c7a11f429c84010e82366c00b871f1cea0b1c32f8c0b05561b2424d89f10932080c104808d0fb628648c5802f00de1b3c56285370642156472781bb18b2328a364c5390e9a38647f086c9257e5c2453b42ab89420aaa605d0e31ff6442cb438f9c855714e41c58e191fc21b2426484c70aa6149c11b8e8b06b6082418482e305660aac7248c0a9d171a1cb3183069ceb014c3318581257e39be7f083149cdb115c8534a43872a372c86090bb218e3fc4ac888c9102642f42e290bf0912290c2214dcb9b962e6c624836f00f939ae85d8ff11e7e42fc4a980972b22234c41a80bd01760b1cb488d6e8a43036402e98e107da467c4bd89ed0fb61482734c05d2f4e190c5674e67a7ba0acc1f64e6589da29f40a54ba1b18e128c5d04e5f938608c272ec6eb09d9396e12396bc9caf202c9414e55977212945854e519efa4104bbb902c9c9f126c24c947b03f608243f340539ff6438cac888d310e63e747a4863322165a1c4cd894723ba574c0294e4d86ce2eca656ccad1685392625484a32e922da2723d8990cc52d1e5a38e4389522cea720c7af2aa938f620087110fe538de0218e369c77200c5374dc190061eea56fc40115bd36568ab8f6b03823f3a654d55724492f3652e97a704b12e5e7958c5b206a38ec47589531e8600ec7fa495380863702475cbcd086e234c4658873102e4b942f185c51fed225e2c3857f112d237638c9352919b141c48298a5292518be60e88eb12a504268648f3f2176430486388dd217a00f494385a90d26171446588cd1b2a205c49e84870bc604243fc90810c5e585405584851136154429c8ca9172e123cb574e3b98b638c4349900327ca43aa5e6cff521be0a24b4d4b97972e5cfc5e64e39a8f6550a71bc03b007e3c7a4f0c9e12b3610e480295611fdd38d67ce84df221538ce3498ecb200538c64d88dd2995b12a46564e2fb05a11c2716c0d7276938a63f087db0d9e2862713cb27095230ea712d20f2c6538868838f4f2a5e43f2631ca591edd2ac623f8ab10909316eb058a208dab162436a4ba19742316c1b08c629c3f432c7c984e12175386e1448e1a9bd737ac21b952711a63ca441a8002841b566c79490051fd23ddc01e820d2a8d387685d8f9309ae430a70dcff51ffa135c7bb44cda19a43747ca9649215106962668f29200a06947fa44cdaa4e3d0c26690ec9beb37646fa80a11bf138665be84a91c2f123c5b54e159a7e29f433849879e863fd48428ac5130d36e62c08662958b2b148744d09886e23244098db91a123f6a6dccdb92a4d36a66d490d298df31bc86c4e0da00a424c7a9989521d938267a790012d8e2882702c9471ba531be7a78fa3038243a4859911b111a3e8a60fcc1f094a2c8a59acb3518de12a459a4e019432127a6fdca0d061d37de7a180391f2d37aea938dc09ba73feca9390e29b8b3d3c80082d521b1370601e8f289b730b54bd24da99e923e740e08bae8a5714ac292847c9b4b13547fe416f9e863fd401d816e9b273fcca9390cc9a133fdc5bd8ff89963220c2894ca5897e141a5d7d0e3215a442c4468f9c9753328ca9390df21c2416487180a121092b1682c827f1fe92a6e4468fee945f13247f04a21a1d2549c80049ff897a632a4bdd4dd00ba536c06c830c908b2a8c51047eda176549c7f845c1820621122afc01525ad05be7fa90ab326e439202bcda9039e157a023c7ed1e523fd46da8fef1fee3ddc6c99004801f0dd46cd868d196236e422786530c922734c56816f008e11d400794710cfe2b448ef940d0412514454d400f9962011c23b816f089e36e432b865306ea366c00b80571012003c354867d2faa17042808be312f627fc20c8879305e0fc24ffc3751b72113c658816f008e11dc23a8057002e194c00786ad10121aa42e08d9b0cfa5f542808be30e3e1a343a68ac511ae5114be18dc113fe2d0c2528ca493ff36acbbb8ddc92f70e2c8518c3107d619c23f6c61d21be43a482c8f430b8a09fcbb045c180ae0dd400b844f10121aa46588653001e36e40b7804708ee62b44e6865717525bcc45e88d70ce207940a78c3129ee5a8202bc16f1962011c23a844f139a36e432b83751b361a3402b8a9b281a19ec33e97d512f611d423b87ed13ad015e1ba844f196205bc32980170b82015a4bdc1f72cd650a202bcdb9089e05bc658804708ea11dcc56865706ea1a344ff80570ce22ebc1ca8dc480af51448e383f2808f05bc22798ad139a32c46dc86490ca60dd46cd868d00ae51c433f8ad123be28bca068209011a51440238a9a80af112c227816f1962194c1ba801712f6015c0074c59885610dc58988d32f4a20d45f8d50f0182025c8444ba986f65d124bdc16f1962194c2278375002e1a344bd8a9b101a28c402bc6ad1946015c30ec9eb2a4d015e11d90e921be438482c908521c6169421285c50912015c30e8a4695370e4c6e9497b82de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c037456b839e2052106d251100e1e5c2ff406f817201bc9db855f00de0e4402984630a0e058438d862a80b32ca42548c5280af157c1fe804502720234117805900ae127c3e9931880df0e4405c8053001e01bc59a807f0a0e4ed406a92b92dfa1c6c27f856b1c5a090c72d406f8a4202e49da80d500ea0e440378121113a0ac4bce406f80a6148405c83910a0e4ed406a92b900fe5bf4225871b09fe01bc2b58e2d13d208322b5c4bf023a11c42b596bc841b38b426589f10af502e6106839507161c4402989ed2dfa01d403f89c901724eb4233802d0e9a112c9ea947b027a462c1ad811d1fc2313205cc20d001e02e24f8c9f12f8527b61ca820d00a6003c2af8b3508c61d34225850111ae131c7f089e198e612a4599420d95ce08324e5c2c718c524ee49d8e710c8518aea3d89cb09fd0836225820c845b123c66c420d80a60e541c58401077227b4b7e95990a02003c106862b19da4bec11680231be6226a315c74d08020ee4b7e871f06ba019424289e11fc218ac1a18c5b1c6633ca4f0c4010a4626a4aaf89eb14ee01bc01196348c5725ec4f08a69275a286c23843b98c4e18ac53b420d872a1d3477a838b13da5bf44e4807f00ea566407485010e22100438f8053001e01941068ced25f606ec11692b7004604440898df301b20d6c1dc97d526a611dc29997bf0e66635416385e31bd6383487384d121c90836acc80e906ba25ec23b91b92f8627841a18ac5143600b418f85e3144238e410649e19dea2784510ccef17fa33cc5dd8cd902921ff41e6924e94374d442f149f18a463f824f6c3950a021d34029800f0abe235c4758e6f13d7148c263497b9bee010401e8f1c91d75f0c18a4053889e014a453cc5707962f7a06bd16d16264102029c0d706ba014c22588a7220e3d2487190f9007a025c2d1843711a620d443988eb01d24ae49da9833017a035457c89b091d73fec455c99311ae3e72453c05301ae0d7419c844b001e229c95c93b52fc660cc06a847f3172178605c807d1c1265142f08bbe914f014c06b835d0672148600784cc8673126c19c849881af014c22580d7220e3d2487190f92182168c01e8437012e234c41a852101d24ae49da80bd01aa0b1c4d89471128d14866cd844b00a605be7fd90e307fa38146e98d9d058e4774bd0841328b601745e640d7889611fc0b780530896035c9da80d5257260ccc5c8d5a81af05bc02993b501aa08d495c844b01ae202cc6f91b529b6148206bc39100a605bc06d800f0172112c9da847d01aa4ae406d85e301ae53ec47540d7a5725bf4283949300de4ed403f814b114e4a3c45580d691d701f4c5c87b51c1238342f098031a0905be225847f0896003c0b790c71fe23cfc85f90bd1ab642ec2d2960d09122324409963320aa5e9c364c499099905be0b78d9b0896014c0078b3509361264a3d81fb0fa6462c8da8521b172328c4f58ba882df18cc2af844b00a60ff4007816f0e3e202c28087410e9a0dec3f992fb1dea0c542668fe1093627c424c947b09924afc263820303f60234bcf8581199246d40178ac51a12198c1718046899b33ac25484a316a905be225839100a6003c283816f09361264a3d81fb0fa6462c8da8ac5099a5af20b7c16f16fd13364aa861d194505be67585e1095243f4879848916a903e621685a52b9902e662584a318a5014e2278b9d0896290c0b7880300a60d7462c8879148a2b4c287864d0cba469450d8a6e80a705bc0298a4301725bf44ce807525f604f40118111045a512407c80d9077255cc6ad43b9845a1d041c5835b25261f0c53e87328173014cacc816f2fb603a41dc90bb1fe23cfc85f8d5b1f2610ac04b80b921721ed4171858307d10ee602980db14861404acc816f2fb61dfcb7e899d0e3e003c3a0874d07161b242f197c31fc21e743da87c309920ee4266835b0cc215bc118918a82df014cb7e8a4302de0d7429092fb027a0444116976f01f20364a6d8837a146537a290c0532b322674521800f01b611f429087450e7216e4c4998992b2a16242cb86bf070214dc9ee85588a43014c06d8a430a0205bc1ae96fd01d21c7c00788370bc63f84264976f1742469496994db12f65efc73382b327ba397c266416f80a603a45218e6b07161484b7e874d1dea1d04074800f25f604f40118111022606ec95b835b01b24d4cbdf847d058e357caba8397144237ac0b7452180a603a45218e6b0e9a148441bcf4921c643e48858f9d1816025c27091dd128e20dc0dd98e08a43014c03f8a430a0201d44ce80e91cd61d4c3a680db2dfa0e2c4e487412b32003c29085e32f863f844d484c914ee0d6c9498e69045a0b944f68ab707d91486029807f148614044ce80e91cd61d4c3a680db2dfa0e2c4e487410fe6003c331847d0b0223ac7f089a90992131453b835b0aa65cc473485210ce22fda475c0db0bc733942518cf280a7290c00788d700a61dfc40185e311d631663d7847c91d70d7438f86c910f229143ab84990c861c3459a92d32349178e2f1874d0f6242ec7f88d6f2a4d178e38f88d70efe1b24280855f001e178a364d0e322164aac7ce45e388fa1544155c4c71cdd014e00782ab00a616e4c4998990cc60b1c5108dd306ba235c00785e3166a126c24c947b0412618ca6f45e39c360c52029c00f1486235c155847d0a720d74280855f1b36) (ReplayFast.packedGroup 6 0x16a42118375002e17f435390c1217a280494385cd0d5a2324409892316f6185c85f8a592101316662c8f5698c70fd45a04c5ba40210da237c46f015923be10488ee98b339fc7aa80371e6a171c62c4c259862309462b4c599eae02bc7aa4c4588fe56ac63e83ba881b30dc63b8c65166610346364c2baebe30ca583c227043a2c1a4aec95d0e5930961e98bde981f44e46ce901a97ef405c7f5901b1fbe028480c494da17637a4767905521823cfc84084230e06177c01b804f2552430c4a690a697d7643c4f64be38b56373c1294bcd8e0613125dccc5717be49f46234bb3ae8a0dea4f6c9ed29bd2e862318558973b44bc5899012948700745214b978a26216a5c0cffb1626438a5aad8af166d2be664a8c828e4b032c3368724855f0abc5cf4ae7893e038c9e64ad99ff63b6414390c095974aa48604ac58bfe166a2dbc5b725d12a76551835894d7174cc4f4a699ffe0a1c76e4a43803606e43c94a2195460d5250dd70123a1285e7708ea305b239ea373cf932176432caae90a68dc316d430745738dce15cc370470d8d3a063c34f8de90dfa432a385c70d0e1527b64f68bb706be2eca4f6c36b06ca330a300c60113d927c63c993cc93db1d0c39b84ed0dfa1bd24f4c1cf0f252786336936e8e171c2c0c749c9b0fa372a08cc119065914b650c84988043008466c44cb82c2524c109852d099526762c78db8930f3dfc7bd43fb87f62daa4add1692a4e40f2290c521094612a45c048ab9b8629aa453c5af23192276251991a8efb1df40ee48998f461e5c56f488b9a9214f46a3487d894a327241bc20117d5074e0ec81d3042520560da85368bf71fdc2fd47e3835a635a3efc69322291f5e3498fa482130c54084473380b2374a317cc6513c20fd21bdc07d06f601f462283691735178626690c08b07619c283456b865a5c243a84521972212946a145118082226208cc1150231130e87b90672126028488044b5942e21f426f8aca885b1f943eb87568773229c623437b86e23932186c3e103c908c62dc87f30f2e198a0b7c281027d04260848bba824b3e5c2678f9e82133314b598cf281d3320c5d3836b186103562e3905a81733dbc1d38d6080a716e472340479fe6534c866400f8896003c02380531e92438c08480e9257202e4c198815211643047fd85b12d1636ec14480f5220d02e6084800f276a035402380b88213011c08490c121c63fec22791072b2622aa084cd9b008e003c05cc44f02dd01fe401875680df44e4a93901a801f113c03f806f01d2011c7fd91070512438c7a4800f0b924422007c04721c63fec2d8910705123d24b45908b00a6003c08480b9221504269fd84db08ee441205cc51123ba2c4a03fc04721822b9c02390c1072a0e2c87180471e921d3488591071ff60cc438f803d2b2243bc46488d31196171407e8873102e4acc61597a121a60d0c85695b50d6a3e74bc98d5f220901be0378dcb008e1c7c7fd90e32b22234c43988cb102e01fc227910680ff10b44c9905f25ce3e72037c04721820e541c5804700de2b9c883406f8e3e011c8718f49007a168c21b88cb102e232407e8331001e3fec216905f06864b9c7028dd31c6242b47ce91dd0a2256d488540478896113c023806f00fe4edc05c947b00a6003c09281090e3e2e5a092c55f1b36005c0078477024a256a09cc7b12ad504961fe8139045e15ac95a410980fa01641b89747161502e6a3d93b7090e014c85d8f3f218e42f401e85a3086e2324409963320aa4b9c9a994db231615f42c3849f03f60824929841724aa307440388150fc6227203fc06f00fe1484023805330664ae440a97e3001e178203fc06f008e014c85d8f3f218e00f42d1843711a620d429080e9257260cc40a837a80eb58ac177406f817201d4023806f2dfa51ec9ea918b30c620da037c0b900ea011c243947b27aa462c03740758172042403a8dcb0e3e011c5cb40759b965bf4acc899d008e014c007850108ee0ee403a92fb027a008c08984c30e66275c6d68a4480eb090c00784770bc601fc03a97c30b720494186802304622e8413688e1302d08c6118836b1772128c5df43b98772372a186cad901b200b423580ab098e222cb288a0d061a1b0c3174109817203a40238053001e019485d842b12a610dc46488d311e220d41bd81092c2a14240558245217603a42c18477008a431403a802d0562044486184b5214d0dee1bd8f3e8b073e4c85d90c71e7e11dc8628583038631a416387de8173011c290848728f602e438f8053172e157c97d800f08ee256e4ad8058824b5374092935292b7003c36590a3062a4d4cbe181258b120494aca40b99b36372c85d8f3f218e42f401e85a3086e23244698813106a256cb19800920aa4b9c9a98f93017216244c38d6f309e42e24c3d8b925362276ca18d408c3b1b546e843b9a1460fdc5d0437ba102650caa340b99b963caa037d0bb1fe242f482a8e252b21015e4038c0e808f015c05c93b501aa0ff4b7e9599046a37cc029806f10164ae41bd94db236a205400783b908e21404225874d0eaa0efc074871f008e226c09e89f10bc5011e319847717c6511402398bf0226178c4c38e0d0c3a369240aca5907aa550a313d7090df90aae3138a9c80af157c05c806f00a6003c290874d0896140402b8463055518ae61284a9163d15ee1f0885280df)) (q (ReplayFast.packedGroup 6 0x17e431082e30de2193c51d8fb1032606340c0837d1816012c63c8ba908ee2bc4b708a5b1152635a63cc01707da31e479a97c31a52294431580eb03863a42310c4510bf20a5400b87550cc216cc1ae82e50c4a166c7dc8fb1032606340c0862114e64c84532462180961bc41638c0b05ca005c6a58621056e06bc01688a90999352e09d8d4a9f77550c7274fb98bf2005c2cd82950eaa0b1c9b486f11f6206347dbc4cd18153ec6283961b071d3ebe23b85590ee612f4b6a825898f316cc23b8559036e31e46c94fad9bde3cd255ec0eb157a3a8a7c6cb131b6d3e0e0e281c71e410c960a5954301560c92630c7970f4631825fac38f0b060b425dacaa306425a9c9624abda9a63e34b4548e5affa3e0a2b6cdef1e3d08f6472823c879701f45fa87f9176a15b41e58abc91cb239403e4bc1963212a460043b99c322f041dc491b9bae246a5facbf51cc22e4a726c9fd02b60c226f7ce4d1bdd0c264c883089f5708bc5194fa9a50604f2660cc4d18ae5b4c2a391168adb08742b64bb5998239845da4f9ba10a534c7f44d1786ee345a7cac1e3257629927c7c15b14753e360758ed29f17439487684d121cd3e26bdd8c6789a65f022b1c3f50ac6319a7c3c4cd1ba53dfe6298c491652519c6204f7ba00a549c8764f7986865522768cff321b23b44867958510c93db65df96c1198d386e28382d11c360e3a7b5c34b071d3da655184549ecf126c24c80e32f0d3d6e96395ed0b1224e2475c8eb18153d5e9ff8cd89eab2c4c86f4f41a00a2c4c8764e49831a580a6e4c37d06fe0b426a5d0dd1f2a43342708dc885a30b442834d299e52534c7a14bdd84c20a7a5eac27706fe09ca5e8ce911da63b344468ee2962b5d04ac18ce9071d1c265ea8b1517a21c245ee4b859a6a2e1469487091a9524a618a8e488ef3197c1f6838f232e099c1348a3b0ef24fa449449e984aa09bc6b389e89e733fec883828b1db127a64f4926c9e6f26448cf4f359ffe2c4c8734f1f9ffe444c1458edc9e37415c76894bb21993c5674f813f13de04441ad4ecba5425182763c4a309522da24e1c26f2f3e017c24e413b938604eca7b4c0989523022733c5ad1ccd3a2e745825894ab037c52a4ec380be127a1b9c7d306e513de3e884f6963b128c58e445588aa0e32621c66d0cd6310a204c66d081129ce0c68a729d7f05e41094285a0223f741428ea49d7b075c0e882129d3f004cbc44e9381d6278a70dce1b29253a2e289868a9ceb17fc99f4e4996ae336465b8cf3044a3922739cbbb114633626e4cdef1b9139ae3b798f29cd3265c2d785a522f1399e04a84b8996332c41394e099cce382481790369ccf412c82190309cbf47e490a433b867633da6f7cbfd0a96198467b4d278a76590a445cd2711164b449b58dee9cb708ac7124dc999b2372418a927b0bc5394675a80eb1e6139362a485470cc23012724c66d2ec538e6111991a9c6f06b429849d993b20e4a719c7710fe931961fa8c649c5b1f643f084b29c37386cba64e2583ca4aecb1e4e1babca1b6a295c52b0b05386602c8c5316523104336992a9c13136c26790469c0b19843784df7807a55426f9d1d32df137ae3ec87e10fca12ca6d8ce511b6238dca9392c922d5373e24d84cc95f32be46184c5b941e4b2a31fcc5b0c7d20fe13885130ee220fa6ddc57d0b0e1624b1e8d0c907f09546b3827104de2bbc289801b003a20fa6dcc287051a41225efcc4717be0f0c6244d9faebe3122471c8e31891366e7ec92fd1fa613547df4d938eee14da684c1db181901a6684850500d13646c34807c9abf3b4482b8ef50ce63fca684cd0908a1356e09a813703a226445364d55803614326a3c1992fe13316a358e730b351cb63fc872c86c701f466c83631989350e86490bb1fe2172479f4d2d93ea1ee2688caa3121d34260348ca11a12243c38a85d1031e2652684c29b084220746aa4ceb9be236746db4cc994ca14da661c3ff15e62e92597d2e1165d21660518858994718549e04ba1890a2e8423f4c9d986201f41b38c7e95035b5c5404c7382221d42637cb0314b22e9262ccd1106c234b22f9c5f324312ece85d8ff132922c4a5bdca010d4d2d166cf86a480d301a42284b2da57e3eca58bc5c70d3527763cd8440929b2dd42528d248b9b0fd461940698c0e01a2205cea31d8e0b2c73d4069881601a42e682a11b951c3676c8ffb220e0c7487145cd881620341508069315a2eca169cfa51f1e0b4c78e440b8c1601a41bd94810a0d08f658b8b3907962cb20d9cf3f21020b3c85c406980d240843468b7b18b101a62e686530c920dd400b85db0d3a1a7c30585f1031e06cc1df894d250a364456580692efa102a034c18f0d3a1a7c1fe85df00d242ec76790551e7e4204bba870d214e430c11e80950b5a042c4ee494d8b9a1a7434f85f10cb6194c3248375002e527ca8c8a090966141a0d9c65b03663cfc85c9081059e25320d9d49f0aba080c0d991df28e117362e686a488172cbc1148b2f166e102c59545cd8c162d141df85cd06ea2b2c24285392efa597c5974b4585de2d12553d74916a52a965538faf154a3eda5a2c5db06ea2b2c4b88b491612121429c962f0dfe1c045a2948116792dee85d9055316a431a2e6c6a530fa17341ea880d24a607ec8ef847f2a860ba22e6c80d24a607ec8ef90bb1d9e415401b823d2192) (q (ReplayFast.packedGroup 6 0x1442e04aa7a236401487b8ee30cea3d4a2e0d1071f3a442c87c8f491ff642b42d085c081133a4478e8fa31f3219d47bb4021852a0a4c031866108f211d40c282c7011207940a7919700422a9c09d982d111628ce602854117fd275e01995a491db23b401c803f1e5d23b67be803b1e4103c67c180f0911744143f5cedd01d63d323b9d10d1f42136488b455d8ee6444a0c2c18d030914c67ca82e4830b018c2248185001e018c02485bb0c9e198423a8479002e04f44458a250aba073c1ed838b0bda04fc2988f15003a04443a98cb109421faa2aec0630b7611e40c284750cc204f4024888b001e005c28088ed1c921572476d5ed035a3d6a2aed19909360b1c044855d166a148478f878d1079157625e855c911706141ca48199dc63b742688eda830b018c2248063009211e40c2818d00c617b4327866108ea012423c80170b7604fc00e810d08960a7c12a8d671a660dfc3f5947b2e4e12623f5c7eb0bc615720c2c111027e05040c2837d283a0c9a3f5c4cd09791dce76e8fff308243c238bced91ff643bcb7d91068abb3b647fd90ef220a42b487c8f49220600d40288818897b442c88284d1220502264768ed080c7018c04482990c4106be7b4838c83471c5c51d405b83aa073c02d40c39cd2265c81b85a12065022603184bd0112030c00783871c09030e3308089018612f2044c0630c42018c04484bd010e1f4c941808b06ee01941ae81a3311e04220d1c2c700c6068c044865f0fd6021c3b9807b010a302c23b855d035e13323f5c089097a018c04587d31f5112f6031862100c612f404481a30ee6197c04380170cc2022c042874d071e2c54a3089ef26a25c2225ec063097a18860ca800e897b188403180890346197c043863306ba222c03d808b0fb6021c00b8e9f139e0ac425e810f1432275a3b9c2932315188632f808900c6021c1638477032a003c149807b010a15740d78f868abb0b1c57641a380c606540d144bd8fb61f8469241a380c6197c0448087002e283400782930c42388c031800f0526197c0448087002e283431086ad0d121f6c3f085070e3e349416384cd1b6102260318089034606540078377070a1dcc14980870cc201941ae847d0aba104c1fe8afb0c9e197c00b8507097a37ac3f584b502111576043801708fa0b9405589cf0a0e12f66e68f8e834702243b98063032a003c042807b03460f847d541a380c619840ca800f01120e14042807b0526021c00b84bc81131dcc0318195001e021403d82930c9e197c04380170c660d745eb874d034628ec044855d05c60c2c445d7c31251157623e888b0ea615741729543015655149b489d514ed02260318087002e0654007829317ae068c51d874d0ea61dcc042807b04f2197c33082c706ba11dc044855914662bb61718ba8946718cc5768a33125207f43818fe081131d3438f8017058e1ddc0448a7697af018c0438017032a003c149865f0c9e0e3c55185d91f6228ea445c203093e365a25ec4770cbe141c2ac8dcd147612f444f477380c606540078085010e005c3b9838511164a0ca748e9f0fa22992445cd5900c51dce0908063032a003c042829304f2193c32f8087002e1984163835d19b62894280874d03463924a748a3b0d9e1dcc6a58f3518f2222c5eb4d4b810e11dc6a2c4991f0d336e0318195001e0214149864f0cbe021c00b8cda9a67203c2838e2d09fd34960c48045317e53a408886ce99b70e3c5518f1498f338245898f8a95db53541874ab3871e3724bab850694e7295424f4a65935a141a521d0e929a64002517c4d71ff927fe7bb8d9d1f2d276626b90e292eb0ffc193489f836a364a441c281317d1df67638b708eeb43a4389cb1320011a5635a8694835f1a240a581ae8d2b548c1264325834639920d7c7db0d0a0b94192849b1c9e06bc52a4621810a39340ad82b5139d02266b38df11c1636dc7098975113d021e0448087001d0b86170838c8b9f104c407452f948609ca1ddc52f07761dd419544cb9aae129c6a244bf9a4a129c6994415a00a419c13e8ee287db2b7c1c74027a216438c013910280c703dc22887550cc2018c99f85d10daa16cc2e7931b07da0ff420e80170c6610540c684bf07c229cc42894d505ca37ec53244bf88a219841f680630eaa1b5498d86330772495c25f8def146d12fe00b85b308ee14b4266401f803e0ca220ac3fd0722141ca4996bd2e9a12fc36d83d52466105426586211cc63892310c017027a012c52a83b9099a495a295c1f909fd018e00b83ed07fa198422885b3058e0d7413c8377070a0e0c14a85f90de2141c031841307c204f43278a3b0e263ebc605988f0629018e28380170b66176c163863305ca1894389852b250633143e9806313a247fcc0e8f8680c708bc28380170c42012ca6a907700c628ca310c1211d3e55d49b4985b0a7201f4266992f0d2a3db2295c01705ca18942cd815b027a012c29582b702be00b427f88a913fd14ae00b82e50c4a166c37882c7064e2acc6f785591e690fb607b80170cc211443aa880f0b661884c2a931b267e173c295818d03021df41c68adf15da220c66d83ec8efb11442d987550cc2203c00b862130aa4c6c2e7852b0a0606340c98165267e36842e886d50efa357c22a8a2f004114ae283839313b2524c2958ade8c43114400b87550cc20b1c1ae8279052a) (ReplayFast.packedGroup 6 0x5c4ce895b0b7611d4611852d0a6d256e09e83d291071bdc23b8479197a4ad409e87e5899a2ec23ddd1531b3a409237bc1a3003e0e546e590b900fa3fc437b82d51e7d15be51581e281af38246ce8f8a803f007c06b84792c0a17b4283813d2332467408784ff2926078c3ec87e10fca08bc53c8b6281af007c06b813c81e30a4c2ec40d781ae155c27b837303464664918807d0ade0e3c37b80f11c291bde5f988a28adf035c2ab9231233a13dc0d182790ade1bdc9538d0128f6133460746f7acaa34022b7c0d70aae48c427b8373037650f4283980d254e38544cc40f1b13a340206bc01f01ae33b40784419991e152c5f340d781e2068c4ce801f04f210641bb86f71d3e141c2b787bb01ad15be11783fd233211f4441862314ce114206bc99d08ee154c96e856f059e035a20cc38f083218945338e9f28e209846e48111317e2f7220cc38f0802203c283871b160a16cc20c47bb93a2143220cc4510526386a078c01f027a03c40d1899d003e11f431185071d3e1eec20c867117e51eee6348a591b2e51ec37b8e2e88330b3c037895b1382214c24a40f18346267400f827908ee075c2a985071d3e4b7407886f7083215bec0f84cc8833035c167850d232a106c9538c0e81af323c643980301ad03c628380f11209081e23e862314cd03c609e85530b05007e319801f08f211d40f2820706e6126426680f118022fec2b7991a840f007c23c81e50a0e11d40d185bb002e2674b7797b5184614b420c8b6306ee01f426687f9059e081a29bc4cd059e302a20cc80f16c60e3c20093d6803f005c5f88419003e14dc32e8373100e1eec4fa85f90a0e373414984508a6f007c5f8841906ee068c03e87f903ca081cbe18cf717fa0c54583420780fa323c5d38be7190e31fcc01820687a7053cbe18bfc803f2fc420c837708ee007c3bf87a9236a07ec24d84cd1b52442c7a490e323fe610c881401f88ee2fc420c83770346267429b8559003e60b46d484cd17822fcca3d8e4f19220f4c57684aa8a6f0ff4a6a822f10a2126c08c8d5e88332fc40d185372ad6106420b87d303f611f43118a671c092c1e1e9854b22ad03c60788d948a6f2fc43198477197a1334ab58419082e4ad42ac87cf03ee2c1c29b896123fe36a265ec49b03f612643e9841a960f3e747a490d303822c1a648ccbd1a0a50e45b04bf39c86322a583cc01160e2fca5f8cbf1192135c60f28e2497e32fc41c7835d04f214e423b822d1ae237865d88bc113fe123c6f04d718aa653542c1849b1abf13346d44bf197e2324603e97c3062a39ca5f8c2790c6614e423b8c9128f6126c71194d517e132466fd84cd1922113c6b84c91845a133464841a39abe005c2838e2d2c0a17b4086815b034613fa716cd5f08f207946f791051c4b053c5e04deb821a13fa6afc0631abe0b1c3f64d5f9bd6018c00b8e2d1c4a357a716cdeb00c618cc7118e25a56a04f2711c07d2e96295c60282270cda12a49b74deb9bd6003c031865f0cc218cc71192b51a660ee2711cdeb00c60b1c6e58d409c0b127c6fdc07d099a40fc8604df7a1763cfc8408ecf2196399c8604deb80c637ac20b81fb08321f4c163849f1f6d37ae03182c71bee113c14d804b1bd537de03182c705460a740428deb9bd64a9c6a04deb84f2018c163801704d228ec5c0892526a21332013c0271ff523be47783569b9f1894b7f828e97570fd45d54db1a6d25b5c24d4d719db243bc7ce910b21c600ccaa584e124e253f2583c66d0ade4dba36cd00521ba0b547a9456f84462c1a167c2cf1ae21b621e3c56f199a0f1c6414305860a5b5a6d0d63d0dee05543ea48a3974e228c6414d9784c25202167cf2f1fda0b3c8124c0b974e322c71c8c849763477460540a1a0da425489b80a122691c562c487152e01295e5d8807c847f08ac52b9077291a020c11f4d5f9b9627bc9534d598fa237aa4ccd0c521023cfc86590bb1bee26626abd2e90daa27f26a5c00f1ba934ce6ea92e90841336e551859b143217e413485d8991b089cb6e49ef93de3154b5b8c8d0fb21f84312860515bd2d8e224844b05450d9e1b6836716c527be62a8261056a0a6c1ac808513dd2ec665a836f1761301666f836f177d2fc685c90cb1e7e3e4c85d84e12c6d2bc603593a08d0b1a1424c40ad835202b2476c401068e1fca22cc8ed220a3e748858f491ff6070c5f8950b1295061647a910281a7018c23a8af105c600840c2863308f2116466d8c05099a2bec0698058980b0dfc266860d1809034e22580d299b718cc0c28af105c6018c23a847908b232c65af84cc88b30b1c1ae908b1f3a442c87c8ffb17fe11641788928984f2d8468280c919c530162258aed053d2bc60c28af103ca19840a78bc10f192bc623c806290630c0c9e6478d8f1a434a010c021032a018c23c8475004205940c282c71062301457882031b9d3016031847508f20b1c0c2802102ca20c4031844908f237bc33a49c38942270a5ffce35220920c67ce910b220a137c4184bd786fa2c562508aec804300841ca478d9f3a442c882878d09be309a57dc4a11ecd1e36885878d22092bb624c87798936017cb93402180c6008422485c188960a7a010c063087e198423c8475030a005c1638293052a0084171838f0ef2465c1338a5b0b8207ec6e746759e9a444c7ff8edd0cea43c22e0ced921de)))) (q (q (ReplayFast.packedGroup 6 0x8fc2d9844f1a66355c3198e18847f113c22485b30c9617c434f869d00d229ac609823f26c2082469b44598cc2116400785050ac5195657d84cc8adb441c7fd82892181158e0108459001e196c11e844b031657f42b143b987c20ee22b1c3bf058e158c4758dd31ef614e418a9803184d158e16388eb1ba611dc19c84cc8a633f8453c445988b208f4010865b077e37541c34459847a00846ea865b0c660f84c3c83b8870f312402c975e847b08f432d844900c508f601083870ac608f41f0865b2bfa034a1c3c6590a6108f62b195fd0cb6018c23a856300420b8c163863301a60f541c3837908f206341ae819508b208f22b1c3810892196c010856307c259cc06945638cb6008429895890ac5116677989c3099a11622b1c3810042196c298847901a6003c319856d077114c61f187b101a50e0632d8062804319840104371947a2894343406f8a2609da010c06f0ac618341b880170702100c0108531053a28ec35f82e5060611022b1c6f100410e0603780210de21834c4c80170b7227e4c3895950cb60dc43a282a3053a01ec042825504ee359c4929351070104fe38888ee80df01bcafe802080df008432a865b06e20b1c09f82e50de2565436186bf3036100c31984410e9219943448303321e01bc2b1413f86e2003c01086f10e92375432a84032b2a1afc22086890d8625f4c0d865b058e0b94181806f03ca04fa32ac0212bfa0dc432d8021001e1bc4aca987130361b0c38a827113da108485c8aff1efe0a9495045318bf2099414e413f923604fa1b8d58900410c3633a910485631fbc3c740218cc2196c010413f9422435a09dc13f29d237aa010c37108960ac400f847908ea04ec32f85310042063418693170fa612643c645319a66330403e43718562007c03194c10276197c32782c7002e0dc46a088eb103a11dc7c38afb1a210dc6158801f0276062c15880630cbe0b1c69987328363443426a911682770ac400f989b01a62d8c15882c7036223ac158801f3136034c04582a3002e193c51585f905ca06c423e829b030e05ec1b88531027649b413b413b856651ec09d45318cd214c21b8c65f0c9e27bc5518be906ad0ac6330865b0562018c06984751cae60a4405813d08f246d40fd849b0f190ac633087ed05622c4400b86550e3e141400782c711d611240f28d711bde0dc23f6c2b11622079413c82c716c63eb2158c2b11622005c32a82c70a0a04f474f89a50bea112451d919d23320b94007981b0fda1ccc6e989ed08421334bb78321104e127a4d2c505027a0ac40078b11002e195438f82c7148a375458e847513492c761638732934b4eec19d855c85632d8c2828e9f027a183443c8a451622005c23e919905460b9403d80850562127c4d2961496232c4430682c7002e195423b8479089e1ccc7c38afb08412c4643c80170caa11e423b82c71a8929d61808a748cab19543258607160f28945bb4abb9b723c4c1448eb491af11dc6c985588def1bdc53c456393da04f446b982f1d4218bc59a83f51576158a037d5950d86643c4f6847900dd2bfe6238c57078a31224c2c829001601ca441c88316263942441cef701d63d8219dcd2706750dc68be8f09207a61048c241978802220a07ac0f5032d0b9e1b8898485930b24173411b8992046a576c0e309352ade1eb9424953b0f64ad94a919a7e360a516c20314592a1e04380f6860b18a418244f3848e13ca529c2451521279e00b837513cd0fbe00d83ee948f1ff4c1d493180ce24c24adc3ff150d00061ff8000915310945234883900a35a2278c4c909e1065e0cb8ce68f77546457f423f848e294a08dc11b156d06c600f8661313611dc23c823f0ab206c42509275027709e409d84cd0f7506c600f8661047e156423c84773136203c069808b0cbe193c281801705ca0a8c14d8883145609543bb81b11ace22a44fd8af319863322454ce4f15da0c84c16423f803e1984c4d880f01a6022c00b822b047e22a40bd813703a211dc32f864f05ca0a8c14d8255153a359c4ad8c2c95332674bda880f153128ce51995e6953b4d4454e8aec80df133403748a98806356c11f47e38552579c29f80b51a6a518c6a74669811608ac8ce8b0703c6098c45487e28ccf199c3348922960f4b7c8ce8704956b12745a34a9d8c9e2a744928269147518ae0a7862a94f32df42548ab4945716cc11c49d19d3e14320cfc19f1fe9266668f991b1a55256e5518a9d06ae09a4b278a5281e317e407848838bf2114243bcb6b12d62c421b8c36f2ed105c61b8817090a345a46ce903c8fcb0dccb77478d829e160c3c646f78b0615342904583983e12a458e8c1e8abf5e2c2a4853b319d14de7928f7509b23dc216ac30f152e080c962424b8076092a0d1cffb1b3a438a0cfd0cd05aa3d0a02bd5790535007e00f888307221bdc1fe81a30c66141c38d87e510a219741b98877100e015ca498583033e5af4011855f25d21434228853708ea2bea428c7e510a2068c4ad47e5803e220c1c88851027a068c23b8479133215443f2850715f6160cb5e499988f261dc429c00f08a1214600f888307221bdc1fe81a3045e141c0b0871b10a207948cc8853050213fc96e899d100e067a428c4770aae154c4ce885125ba524a428c22f0c662144a6a81dd093606a4286853691071bdcab581a30dee220c95a895b8c66) (q (ReplayFast.packedGroup 6 0x179cabf80d48a67194c0c78a0101e1085618a8627190d018e069821500c512fe6b98dec80c7018c2dc85330a061bcc35e86c10ba2008425f80630b721bcc36086bd2aaa1e8c3d8852b01a514ce06985330a0e05940c68021097e018caaa87970b721bcc360858f28d21ec472080d304f20d7422885db052a197cbdd92ef18ce3a447cb9775006e292232fcf1b272258749b495f887a709849b4406380c612fc319835d0cbe0f4c3da8669031a11442ed97c32bf251ec494466987a6197c03180d3002e0e3c20085070e3629f422882951f62284a1e9c063097e034c13c8021003e06343268451052a0f4c09f8db10ce22ea21e9c47707a5197e03184bf01a609e41c19231003e1ed4c4783150c9f438c317d3fb1ff514ce1c18506827f13340d1406380c6008409f83eb07fe12fc40797bf133a034c299837d0a061c743178b048a67018c25f880f0a6618be2d98450827f12fc03180212f7e26740698017003e0df428184510c0a299c5098c23027e2a62031c4bf004226740698279002e0e0c00f862f08a218145338a132f6a188c0ba849900c518be01080d3097e0ff41c1801f0b9e141c4ce801708ee58ac22886051426308c58284f909323f8453c8947190d18ae6ce8acd1c124b1c472462799ee33641e78f568a67008425f95551846198cbda85328beb193425945d19f62141c1c7834909fd14ae1c191b50a56141a1e9c1e507a5159666c8c8719ee0f3c6ba456394b60fca299c4bf0042007c1c788ed2add132e53c84cb098708a426144cf8efa12a469044cba7fe2662261c227157112fea2980d2896b25d449f4459967a2d247308b0881eb03d47fa8f971c5642aa07ad3fb01ea401209fc623027d034e069875508b1119e59484a518951166069850510a5115626d84cf22210ee62478c82873b123c5a941a599ca12945ab4197a6c22b5418540d38c42065c2dc80d30042005ca34845130aa4c6c0d281ae832f188406981970fa61f6c3f48e7508a1065e1dc80d306ba065c0c6850308a216cc99f931b0daa17441ce87b514fa5f0c1fe89a10c5d0e761ae940308aa13247f0862f073a495a0cbc3b901a6005c00f839507221eac3cf83fd032d0ee6069802130ee11421cec01714f2380429694d508ee18aa0cbcafd04b1034e069869d0c421142069c0d3002e1bc43d8819681a7195c0694197900a1aa42f88197071a500c1c843879842129459243798312003a069c62101a508365fd84a51631034e228869d0be216cc1dc8021002e064c0c0838701a60834498838c841b005c01083b908a217c40c9838701a606340c085030d3a1a7c0b2835d07fa0de410681bb23561fd4a4f8bd1175e01f422c8cfe841b1a7434f85f10b660084319801707e228241ce8bcf0b361b142ef846710ba4f8c46b8533096a321c3f18a370419119e1f8839d150231bc4ad82032cf24cdcc6540d38d3a1a7c2d980d306f20d2c61440d38d3a1a7c13a987314d6006c069850c870f0ee40c6818108a21a742f885b3002e28541c6893108021a7434f85b306ba0d2c1c382590b361ddc381833b1fc208b222ccef5134236cc93285651fc25f0c27087032abe130a1e5cb3f16822d2c3978b488773005c22885b30be21a7c34e83910a0e0ee40b08930877316cc12a9663070e359c3ac859a870f09546b386250fe60d2c535420d80fa315c6278c51189a1fbcc0186ff1a8d06961fe820d30ed03d69fd8a9b1eed034e1c88275002200740708aa11e6d008633081a500422d8c0d280f5070a196c3a680d2827f359c6fa8dfe80c7133419d88508043008432d806305c62d7c1638f8680c7196c09f8477034a008407a860d00c60a7412a8d6705460214045807b058e0e1c3a28dad30e2189c13b846711c10e1e13c8a4511d63cd409e94e9242a0cea09fc021034a03d4306865b00c60a8c042807b002e0a7417182c7070e36b4c3886c3027e09da1c3c8791a890ce66f28b94847f2f1c5e540f58de203d20d0c5210dae29e207ac3870cb6069413c8021058e005c5b1805701ea2e047a0864f0cbe64ec11f808b054628ac0d0980304cf34142548b60834309e400b8363034205541338d0d26a2316cbae423f858e00840d28279070e2d8cc9d8f411dea2e0407a80570cb60b8c1df8633002e4a9cba58269147608fcc01833926a22494042804b054658ac09e8d1507b6118c63c980d2bd90ce619c84ca847f3e6c694823f00f90ce639586d70e461c244b584bf16e908fe391872b148621dc2278abc81eb00840d2838700ae2d8c32d827905c60b1c1f0823f0116140c549823305460ee45af833901ea11dc92495ed170231e45ab8c0911050ee632d84cd058e069413c838716c62e020d0ca79034108fe1c3802107aa0f840d2805704aa2d8c32d82c70c6604f4283980d047e0ce423b88ea870f196c0d286f101a60e0c32d8063089200840d2844b053e095423a80d307c20f541bb8b150c6608fe26683ca834b19840d2423d861227ea0d2c459047a008417183bf0c66005c224844f047e193c2b1871f0a0a17d453187490e7a1d3c0d283b9070d069632785b305c60b1c21081a515b237dc4f68cb1279a5c040088d072c0639ba0d2c64f05c60b1c1f081a50cb32d7c325c4cd15b1069692981f7027a108435685b3002e4744b808d0711ae12d40d2456388b2005c01082e3047a) (ReplayFast.packedGroup 6 0x134c7b94bdd89a2137c7914bcf89a23a6a485c5bb12152f2e31282e330962a02588c7f116211a2e30f868a978f3b7c0759106976308ac52d4baf88ea1262331c5b90042198a5d4ca790a8e14825cac0870041208e04b803101d600a441146b78b4a1a4c8eb86b68d33079434c4b8b9b32135c7014b7dac2a11f25bac20303f6077a5afd4c714b511160f28be6805323544098051091200a42224ad584120d5c56a415f82be14aa510d2e930aa288214cc299001d2d2e5898df0934309e44d083790d951d967ff8f4d05b2445218bc765062e300a3f4ca8700410f3e2cd82691a2103ee3f487d30fc21a7463540d981b203ea1e4c22b2712005c041807902fa074c52d43c18792338c64783c119a90f263bf958d07920f3c6664b49802e29cc59a49bd814626f259fc43f00952cf604b9510964b1264182849a963b32fc6a89439171502de05b92c881f300ec13f80f8962319b431d932a951b2a3442c48a38fb21f4428988a283d712bc29d81eb26192c2635991c88ff71fec1b6966e95ff5fdc6aa8a6a959b0a4c0074ac58b5e00d4143825091cf56bcabf95bb29e2239caad4ac18b725ed4b7787472aa909ee13d95e8957b169414586fb10c92aee388807e957320cc908463f8b5218fa06ac37508920352559c041007a3c9a556c2590882515c4fc4aa1977601f41b78cd89537198452497b90aae12041f391990b7a5d3c44091b305d6127cb0a4a998eb22c02541c14b100617dc3018d2c94731ba451c4a718fa2532249fc14b127d298e01082ee94930f9c46b4a438cc2572251dd7ad1afd1456027827d0a2928de1ba8017144e5eca515c7712d19277e2c3857f28ae277a07ad7c301e9284667d81de9413321c5ab8cb719e2213e679884f199d281e2c2821288ab538496e876b0f6d06c67c58455036127ee52a8a6c93eb0a7400749ef948a1eda4f0c03b2a5a23724e3c03b006a39ea4ded45b060a09624d2c2791a9526662d7952304a125f63a694689283543c4a0958e8d3319c40a78be6811b01144be808c854f0a9c34c497d82ee1c124bac3f10c620faa4b7c5810afa392a323c8050b6a1e5c323869d140e2b124b5c7bf28b65f7a3e2c1490f89256e0ce92f4925709546b382431cb904fe2b6813e921743147c98f3f2176429c4b790ca91ff190c6ae440f8d6a040c538436b86d6103a385c7570e161a820f7c6ff0ebe12bca5588ff1202242c49581ef26ad03ee9c4800f01f5253e193832900462b0212bcc7b04ae30c249fca29149d107620e8a6692632fac6e54929938e4dcca3748f38e1e26b2477c7d3180d23b614c837891d70a4c1bc48e58dae5bacb58434784b20d1c3fa48dd8076093a28ac0352a650916122815105860b044c887d488c3186c28a84bb11e6118246dc37500c5235e2ab81e4915711e43f242779d8609da453d0b31d9a0a2c7f7411f8406047a451c34b04e1220e7948e7b05163d3a43bc5570f7d214e3fc87fd1965214640187591c66293a425d2bd17dd17d63d5879f0be9209e8838ffb1db222b4877480f844608a45db4345868a029c10947ed914601f22c2c4fb0b091f8e2cf82908f731edc60688aa84bf171c12f478f8e9218723c6c1cf1d7d1df629d8c888eb31f4c3ed87b886a70d4c46e93f48e7b16ac9dc8e448e67358454186708e3b08a44f047098dae315a36cc7b12aa91b16c3389048d0f332c1514669878e35d232fcc1b18c918ae9708c488c4f0f1c6438be7260e320a217d13d085e3ed22f5cabb1bb515962be85ea8767052c4fa8dc082335d7c64f40a7814e0ecc56081188a674b8466f452b9ab213fa251cc850946322a278d85709e245e42d3917689e3167c2d0917a899726f4663446f9b9e308a215d1392aba44821d4c5ad2c4108c63ec87cf04610dde69890030b3e4002164c61705910c7e1fe93d1245e2bba133c2512ee6229a08fc209023e295208dc94f18910426548878281af30e429e8c3e81a726dc7b7406381aa046c06980630526022c01085010856046c280806301aa13ac069808500f60a4c04582790042007c08484f1099a51ec9a8947104ce5f0ca7480d684cf1ed413398031c1904260328293077e18cc1ae801702122acc168838f17ea132c1d483a7063e00b452a846e82130d741bb8108885716e4aaa94690de61ec43d182d10d7a10aa06ac11b01a6018c14c819f0d1a13ac149827901a910ae360852a833f10ac7fa85a521d10356299819f12b221a44358813102e0354879922520c5067e0cf90008a67437c82c922511b624d4abf90e889e3417c8718ffb21de139e6548958898f5ba4800419f9fee067c7ed4325a0024fec8744215a1da4fec802419f9aca55fa08dc19f01a6189c1c2806305260a6404582790e821d3408d871f06ba005c09f84cd062a197467583250fb6286469297c32f461ed42ab8de0827f441c27390ee8237034c0318627070a067c3a6835d004226740458279042a04fc0d1947b26a22fcc4e794710ce20fac08d8fe12c5618ac7c5419f8cae034c31383850042067c1f583f300c60a643a6812d1012212cc5689cd011609e400b81a3034a194c2998d252f863f845568553098e045c4db84f0833f189c069806305321d3401098ad139a0e1438f827906ba005c2b285330d5a3494bd183b9033e1b64bbb89fe8c4f034c031808b0a0d179e6e7867081ab))) (q (ReplayFast.packedGroup 6 0x1b1a304c0c10c11060e06081828bff03042ff48878182221a2efc0c10bbd166606085988ac303042b0455b8182156a276c0c109d91236060848c874703041d1428181820a0212cc0c104b1084e0608212916b021c97348b38182281a458c8e10b35224659a8bb8911b28cc29f85490a96353a427ccb7109e2d5a43fd241186521163a1855c823332b408c48198182553c073816e8f0b030409a813703a227ea322c0c10c891e063ec8ac68bdf030411585ee8c53030431489dc8e87321c2a4853b17ce46cc644473d95424fd41b147378a723b8c40c84df09b63a44769844900921cdc40186731dbe3b3c6ea82a30e5630f239bc7b70ede1152380cef304f2003c0ca90a28d9709e431046b78a06132233bc38d01ae0e42339c18d29d1185e06085b30e861cdc2fb87f3147a2c122e0c7e930ed16a69f88e5b2c0515bea3d8a59164912fe33e947b15cd10d635b941f1c8910b613f8d9c88071a4c61d4401818215ba1ffcf6f22123d247fd908b07fb00ec2d589408673012424243338f6a55aa197c2b9056e2112173ca1310f10b8688385c521dd0b6e16d8d0b17750b6e62c8bd8854316ac2d291188507234c21a423f845608bc1c541fd90de251458441dd85ce08fc5e940f997ba2c6c19c40c183ba37a420083fd01821c7c1708db7018207f470585a50e3e07746f48d6704aa10041fe8d6d053e0e4c0b28672818307746f480c11c2603e43a5807c81f303e46cc8db7007e359c9648e0a818336dc07c8d99007e03046b385af03fa382c2e3827f123e21bc4a282a11c060cbc6f386b505061b8c26f8e0708f2383c5488af708e637e2141cd671b6e16bc0ee8de9050605940ca86731ad90a0e38f80c11ace07f40ee8de904aa10041fe82828543359c6db81fd1c1609fc07c8d99007e247c43789450b5e07746f480c104aa10041fe810509b22c24a76871f02ca0a0a07ccdb7152203e40fe81dd1bd203046b3825508020ff40c682838b820e4a07ccd6703fa382c6c3871f01f107760ee8e0b03fb112406041dd87fe10040fe8de72a2a176c1ae81dc840b2a1c53141fd9ace0a0c2ed835d0182095420083331b0e112c1508d6d24ce54ec59541dd83ba384a060c0c11522359c6db827f1695077621695588183077430b8df107fe07f410284031bda3764aa18df901820a3c15f8e0f1b0e18442d482db0f0a0b6c1ff83fd134236dc4f0873d07a2325a060c40307fe550c6fc8df1058e12fc6c3803d012e1b2c0dd80c1106621c46f889a10ced1b2e1c08ded097e359c6f492172b02379a25fc4bf07030e0417744bf858e12fc3808d86897f100c1ff95431bf237c46c38db70d9616c44f041dd90fe0a9430b81fd040a361c25f81dd05ca1e0243fc2a50c2e37c44d084bf1f191e160ee878197ce1c065558d988dcb01dc040802c8c2f185c7058d991be236dc54896872b364efc7098b8b2a42381a33bc9af1b6d185e4d08cea8c27185c39e45c3820604aa211c49f0b050fe62e98a1a8753090c500867f0e2a244a1d2c6cd24250a36395828d2b5d0d060b595fe85eb195c54c425b892e120210bca55093507d67a880eb221106f627085ad2b4d066e21180511829033e631806b0b99013627084230d6a00cc0818241111a55748fe9777075205a446487ef01fa0134ada96470336259204cc5a70d6a00cc1d491fd2eee1e143c088c90132232a048c4e10082108c35a81030dca4a8c67085110f0a1e0446488cf042e06f407e89452b6a591ca71814711221c0445988b5116221fc0fa894306820244309825a81332234aae821701fa591c0cd95b50d6a040c12084e10082108c06783a50c2e248c02689650b86263a026c04d01322042067c70107f2051c08182410082108c45988b5116221fc4af81f512863844b4c80cf0b861a3c30982f50ced2fbe88580eb1ea52faec0a8d8497d31ad49404965b10e2594b4c4bcb8eaa04b21d4c3a929f92aae0e08dec92af13acaaf46e58b4e1b944ab92a2937b31a452c982d15550bf633682fc930b0654566482380a2208a164c5ab0591256e01f897729da261443847bb82061ad4b0045558aaa5d321b5ca870f75036606c932c841f083c4de422184420daa2a1c54312b52ed616383c68447151c1114a7580be29d24dac375002e09546b38805136908a6114973b271232321f7c01307dd291e1138a469733165c5da41f387fe07ca593ce151edd1a562d786948b1b16346dd4a81829634b244cc5b9113128563af853d0a3525465cc9389164d15ee6f996328917154c2bd420b8b3611a410542238446122a2b7c859058110560a5822b0add035e06b86a51942035c40686a7243a105450a83d504660ba40c087e6882b11241ba80d7101a478ca668be9194228545f586a70cf226c423398ed23a22f2c6df823307fa1bc40d28951030206346d9841515021384932977e97d7035c9394bcbb1822f2c5f4c3751676035ca66880d31da478c353921d190a244c12b987e9797035c50a98c107b22034353921d2e2e3dba0bac049237d035e06b8ca1101a035435440d78d3a196c5f498ed299a244c33e867f0fb6195c6508a1504661a345f5905f220e3fec06b8da321c5035e23a847902ea441406b894703022f2a5f5c37508cd2fa64a8880d31da533477989130d5108e6302823897bb085c10c821b161d14de29b8bdd1f4e) (q (ReplayFast.packedGroup 6 0x2cec6188c8702de01ac0c68ba683a721dc52192310efe06ec1ef81d303fe200c57c8ff12196432479f803b0b5e0ff48408c69217e2cf48ed41ff83a6029c0ed8c0d14862a1c00b92310f6e07fc57c8a2900fd07fe52180a703b6074c3db876f08aa1d0c86241d3814e076c60681cf03aa0f7c5218a87002e48c47b7897118d2074c03f84490905074e6e5881d02aa231cc3580e10e09029e521923111ae07fc05381d304d6155c1798805100661547b78971054e2842179c26b0aae370c0e98a4303fe235c1ef92310f6e471c7b7897105e62b9c4b5822b00461d445cb42f3a38e3dbc4b88ae7054f08ac6e5426b814e235c3da83bf150e48c432b84492f86336418a975e83a7029c91881d305e5034e069825883a7155c1158a43014e07fc46b8a8703be11240d480631ede516c4b58a112432615205fd3f51039029e46b80bf0f5607fc9188a4307be1f443e988030f5a0ddc54380170efe06ec8e38b2713a6343cb0587652ab2137c4b8838d072a0cc411581df0212080c053826b0bde00bc0e9840f0792229a05fc2a711ae0f7c5218a87002e48c43bf81bb017e0c4c18b8557238e0d3c1478ae106a61f84a7a868906b62cd436d818486a71434011801b0c4a1e7c4fd8ad3293e2b7c3a88a5d1b96242a1a7c557062e003c73b80bf054e0cc40ff89d303a6343a18bc313054e235c1ef8a430456055457388590a1a252a189c0bf054e07fc46b8f6f1b8e131c3da8313001e1414115955903be650c10183c88627235c0ff8f6f0f6a37746e383311cee074e46b83df077e48c43bf81bb1892311ca3788bb115e0c4c18b8be909be18aa05fc2a7066207fc46b83df14862a1c00b81bb0e0202fca7a8f6f1b8e37743da81d31cee3c7c26f8be91baa0d0c45341d3801e01740418bb0817f07fc153870111ae0f7c521834f017e1f64388834b06a201f44d28dd504560d4c5f683df10b20c0428681d30f6d02fe52188d707be07fc1538701069e2a1c3bf81bb135e27ec12c8b27238e0ddc3b289d31a1e1db4161835709be02fc73b8ace869f0d3c3a88259164e008ca2a4317a16e3e447f790b10b5e137c4bb851910de0c5c40d431387be311c1df83130db648e48d98c50854f290c56b88d70f6a0a9c3ed81ff07be48c43bf81bb11ea2154287895f29ea39dc00e8dc7098e377419385a109be103cc8c485583fe235c1ef8a4324621dfc3808aef03be06b49f1885495df08ac11f800f13da2bbc86584df1f2523d68e381bb1f423ffc88b8f4d11ea0b2c886908d0db626dca7a822b047e24c48624ad7963e0a9e0ff88d707be290c54386a9054e2b5c3d0876d180521566248c4718a22154620420f8fb22bd4107830e980707fc46b8a4324623dbc508822b047e27b44b84ad7950e290c46b83df03fe1aa4153894b8aae1eda153c6330f3e27ec2b98701152e2ca46298c47054e31022b9cb8d0bae09d46aa8ad683ff235c1df8a43150e48c46418b3b186251bc461891d0ae601f4643880103fe14ecb858c89279232122b9ca43150e2cec2ab8c310efe1c7c282800f174e01ac7488ee31d463b7426f857329ca252a074c0e90a0a2be25fdc539077117367fd8ed9220e0a2c2e641859ff63e740c2910a8bdf05542f741259f120494bdd4bf5870a0a8a55ecffb220e43bc55e8ed897e319fc38a979f00d12fb6ca184c70e56363cbb24bdd88ea1a825ecc3c11ae92f4e56a919f07f12f3e2da86fd0b352f3616b959c8b53584c36193f10b52580c1ef95fc97731104aaa48b38a4e22ca5cbc9ed2ede372a5c5c971159643247678ff10b56488c02890bc969718743784b41812e00a24ddc137026a5124a1e8da1014609123fdd7b324311aae11287fa867b0cf43f786aa8bcb1cac2f289ba856b00fc8f7825282a34e2400b8991056a0542040d389002e020403b85ee82a305441094b2b889212fc2278068964311e40314b1f8aae370a58dc79312bd2c2658f84a5183121f643e8b408c3b18744028a62960b0b1c4de918e95e70e9c1a34ac798d212023b9c773158e3e7c2688fa684cf247c13347b9802e1ee2577cecf1fe2432c01a85af1bc60944861886f23fe25147364927924e3e9c5e78e9c95d736bc01a956895cf2164a2d4acf881e229a563c77309a6137c888473796ae33cc66c97bd19c905be39b8edc818303040b74a8d81822a321e4c0c10791016e060805a90b3030442c4aad81822ab2560c0c115811076060841c8c8f030432345f5818217d2428c0c110a10d1e0608346868b03041a2478d81821e32053c0c1014d16160608584955f03045f6468781821a1a42dc0c110b52aae0608e7495330304630452f818214ba548c0c11d1529f60608ebc94ef030463949dd81822772536c0c11799298e0608d1a946703045cb49f1818227c2300c0c10c01286e0608af283a703040e94a0b81822c12118c0c1046115ae060856a855703041554a0781822c824fdc0c114f912ce06084b28ddf030437749af81822aba4d0c0c11859263e0608a6c82ff03040bf496581822baa4afc0c1159d1d1e06087469287030453b494181822bba465c0c114151e4e0608792817f030405f4441818211023fac0c10fe91fce06087f28fbb03043ee47c381821f0a3e0c0c10f811e4606087908f0703043c1476381821d8a3a8c0c10ea11c0e06087028dfb030437e46c78182) (ReplayFast.packedGroup 6 0x33ec4c781de81c3155c069808d148603843e9868901e2041c62a826118d2533c14e829b089a2df2083c0d301c20234083860d10f1041e06980e124624a9c344867f150e1782070c557011a038408388492431041e32b80e081e31dc4a7940e181c2155c071c0d3011a2d8c24240e181c22a1c07180170cba17d428340e381c227ec5438017020d03860698557011a2a1c3df84f7003e01fe306807e81a7155c078811507be0f9c07080d301c602349188dc30212077c1018ac7233d04260fd822b2d3e0c3a078c11304562a1c078811507ce038407180170212155c24284811b86077c4e581a7168e10fc539410981c204541ef80e3011a09e43bf81bb030a1b6c2ab81088227155c08a80d324620e3c07883e701c20f7c0468c0d1b862a1c00b877f037612142408c6913960ffc5a38465087a10fc5398cdb098260d2070c0f1022a038c0468a87037605cc03187e10f6a09e400b877f0b7611d422486c902262a540704173950e05cc224806282e704540788a8707ce27ec07187b5238e0f7c04682790efe06ec031847502e6044c07081852e2e0c0cb3d417388ea133421f801715da296c0fd849a81e3195c0788115011a2a1c00b9705135e17cc580411581c6235a084cffb215a3e745ff8d311c55034e084808d01a60dfc5438657022a1334031844b08ea2c5414f41158aae0424046837f01c61dfc0dd811397fe0614883910b1ff63e748ff85a1007e103c85641098c1a0232069c08d150e005c06986030bee1cfc2ab8aae81a70234543874102e6034c2ab8803002e04543dc40d3963e02341bf880302121604194887702e6034c54d874101c609e40dd89430ede26bc089829303a62dd48cf41d390061dfc634896b1cee023c01187dd0ee626cc133886f128a348c7a989d3049505ce58f817282f30efc12a8f6f18f6322c6418725167505ce91880d315360234a658a87100604244a1862d0ede1d0438f844b10ee0efc4d781731ede1df408c41738eca1572069d7b90b7e1d040468a87002e034c2ab8113022b099455740d38e82200c084808d06fe0e24071835d150e005c9188179064e1fd442883ab1ef21b6c00a8023022a370c1df81d9053e3f840698065135a2eb40b98c9e82f313c404680e304f206ec2ab80f48227370c185830f01ba25aa084c7712db103c62ab8c0c81c748c40c680f1071e038c2f6979c81c7038ca2640f181c621dc0468a87021203c422585be821302340718557150e005c084818d2f721214b02802312d63dbc2f6871f108903c6089801703b6370c0788aae8227342453841099506180c2fb873f03b62aba071c0a701c62a1c54d804908f2195c326847502260424a44822b003e370474f8cf48227012454d808d04f22a1c0dd80e102120dcc3388ab4821307543c680c081c7029c2dd847900922a6c0468a87002e48c432b864d08ea46641ef87ab0f3e028c08493a901c61a1452a8a0f09e6044c71488cb07d90426051827903761334070c94722163fec7a490f90b5e2782053ca8700c5023608480e1150e018c08481790aae46643cf87ab07be197432686571486029c070820903f6080c0468a87002e48c4024820f026a074a107c20903f6080c00b899114aa15ac5198b4720be33a412b41d38716580c57e826b06b505e6070808d0212029c5218a87246205e41c583950e222c840e989fb06220de41ca8dc10ed60d7400b86570cba38045a385cc83a7083c1b94179814e0634070c08d148648c40749231150e290c0468179001e03820bcd231150e290c04680a7026a4bec070cc8316764aa41fa408d8212290c053923102f2023407083df03aa073c3d5879f13f629dc0e9821309fa263c11e850d293e0d44546423db286467c519893083a703841ef808d014e04243d58a7702f2290c91882090146650c5cb813503a5028e051850c83a7082407083df011a029c08487ab14ee27ec3cf81cf03aa05e4543801724622e5c09b899114664bac083881c81c302340bc81091486029c0ff81d304122a1c00b92310ce246646b7862501465b5c3d4850d06020384a248a0f022212d41fb8dca83ff06ac39941d382f2029c0468109246235bc4c781d303f2075c27b89ed1b960fdc03f883915a5074e4c781e30502084c3ce87a90f8613f4aa788ff0a0d02360e9810902f2290c0538a87002e48c43bf83bf07be07540ed81cf03fe0a04109808d02aa003cb0289d13286371c6d58dcb12a61c7c17386ad0dba251c26d87eb14d22cba046c61f0fb61f4c00b8b1b047a650c286828f00365fe49b4808d099a1084564423d931e27b20ffc0a7039e07543ed87d30fc205e40848a43150e005c9188209060a09acca1835913da207409a813700fe295411e41799486029c91881790fc21f4c3ed81ff07be07540ed81cf041e0824135818d060a08243f0838b072a0d6c088963d0db61ab438f8dc70efe58146d581b112a61b72135c3071465083e05381d502122a1c3c682812c0a018a0ffc17903a7155c1b94179821219749188179072a200c053838b15a61dc453b81090e221f0c4fd8a430766074c16a85e683a709b42f34179831a029a0b7ca87002e2bf2084ca43014e48c40e9887707be07540ed8dc302de3dbc0ff878d026a04dc0bc8991021107fe1c5839515a6200c5738349041d05be053887703b6074c1bc8a43150e))))) (q (q (q (ReplayFast.packedGroup 6 0x290c03b817b026a08ac0b2807f150e005c918877f0fa21f643f0943701461a8c1df81cf042603144c88a5514661e0c3808f6f166a254461b8c33187630bc61a80e910fe24a429d8c43013a1024a3387e3092501fe03f822b00b61ec43d78077148648c40f281e3257606a40ff96130a1a03a40c68ae3190101fe02d87b10f2e1e8c3d7807714862a1c00b923103ca467408a838b072a2b4c71e86e9153e28f4aa7807f2f0e584ca5a411580b61ec43d781e500ee16e43cb87a314862a1c00b8aad1d3e187c08a874906e22694a3886711861045602d87b100ee290c54380172462044c6e589a51ade30c2089c7970f46191c55540cf819e2eaa084c105056903d67ff910d222a423486b82c92161020679f8ff121920ff48404077950e005c02d80770f461e5c2dc80810fc22ab2078c29d05460174037408180b601dc3d887af03ca03c4a1e9613233a03d413c8a432462020436086e902de063407093f508922714c9d408180b601dc3cb87a304b21fcc3d887af03ca03c4a1e9613233a16e454380172462166c50985d5053a52d4040950881e3016c03b87b10f5e46740f285b914862a1c00b862501e2522207ac05b00ee16e43d887af14862a1c00b81e5233a19c48cc81ff0c4a084c078c22b01e21b0c43d811114a6226455196050baa018c1ac40f180ee189452194491d3e0b0a071c7a70f36096203bc0e3311603c407a807714862a1c9188bf30fd903c607a81130aae038c521805b150e48c4084879b149a03c41ae8b3b190626fc64540f1802e1db451c82790546112c24f80f08213016c071844081eb044c2ab80e300ee290c02d8a87002e48c408a80f50026006c0118f6f18d2079452d94cf0f4e1e6cb4a86fd0146110413c94570de60afc2de81092d6e049416d8d4281eb0454071807700b62a1c00b92310232463c3d3879b0146096407a817313f21bac0bb9949068e0a4c1684177a54e1c6c2834173802e15fc5564119822a038c521805b05861db42209456822b02e4a2441138226016c08a8295052604642de845082df13fc2834119a46201dc02d8113022a1d341c7834b0de61b042e84115822601dc02d80e3150e005c9188115053e0214b0182d10dd61cec2ec84ec822b155c071807700b62a1c00b92310b6a17e4300946928ae298c1c787a7233a33a2089c1131ac201dc74f8a4300b6038c91883df0f4e1e6c0ea825901463dbc07a829d23460a044e7411396c6155c9188a4300ee016c089880301c609e44ee924d29c21d0c79a411384f227045b1993a81eb0a8c14f87471ed5038e2ab8485089201dc07180f50aae23bc242960504b6166207aca87002e016c0718a1f0d12290c03b923101ea044ca2497171ede27045fd805b150e005c3608a190b7a1212089c5552d1e1b6a07ac05b150e005c07180f50d02287c3448a4300ee044cb6288d68227016c36187e1150e005ca1e832d002a008c53240f580b62a1c00b80e3143e1a24521807724625124b8b80f4820f20dc3d991c681eb3dbc4e0808c81e32d1c5c040e38aae5a3c5218a8701c612043528c691ede2d1a071c5572d1e290c3bf81bb090231a41ff40e1831a062c151408d8e860ee203bc5570456290c02d8077022607941c49457011a28447b7408d8aae01dc0898195167e2a1c00b855700ee2ec452181e50456016c089838928ae2844b7081df034e5a540ca83bf24624ecc08c812508920a7c046817881bb182c14f4077831a01da069c22b10b2091203bc1370aae016c2d494490456290c03b87a70f36073c0698f6f01ba028cb8b89b702ee304206ec29d0546468c0c140d380ee016c3cd87a701a61f8405196de81a701dc0e7805b0f361e9c09b85570b5208ac5218a87002e48c49fa8259011609e415186870b6a1a0c1b880d280ef04dc2ab805b0b5209e45219231286e10546b093f500ee0a8c3a480d3938a2e2a051c48d14c5020614f817d03122934040829e811b098c03b829e80b75ee42ab805a80ff50f4a38862513763a7a02dc0e30cae034c0468b6300b62a1c051923100fe5f0c06e86db2366321c6789391109d037602d8ef5011a09e40dd80f480ff0f7c0f2405b81c62a1c05180d3011a005c07080f1051e01fc3d581cf03aa1e7c02d829d054625943c98513008a05bc3f9865d275222c202dc5b300fe07540e780a301e20a3c07080d3011a2a1c00b860d01ba1f849d4810700b639643434107941e041c2f6804909e638a2083c1d5039e11f424b85990426273cbcb868681bb01fc4fd808d0f3e07540e787ab0146034c543801715fa259402b407f81c20374069808d150e13dc1b9807f002e007c09a813714e503c606e80a3150e03c2070ca870146037407080f18ee250f41ef8dc10c4a3e54115801e81c3028c1478a8724620374069808d002e03c4070805681e318cc26682cf191631ec38e8c8281c319343d581cf03aa1e7c5488afd12c9037604688050c165c14afd40a3948603c4070855701a6023454380170146370c08380dd0615041e2ab80f101462b1a078c0e10456155c5438017035650f41ef82bb01e207848c88a0e8147028c08380e10aae0dcc08a81cf026a04dc4c8898e822b155c07080d3011a044e11581df238e080c0408c5e820f0384069808d150e005c54b80dda33e098c10480dd0116316a051c0e10456155c31280a32912) (q (ReplayFast.packedGroup 6 0x2e2a168c5d3048618045a542cfa58e286c3a786d48593073c0ea8212820f041c7a442c196a6337cafa8cb4857b0444b0242bb85b23fe215ac7df22250a9e3a985ce851f2294496413f85b204fa13fc24301ee1fa4031899d1846282c23a852d0e1e1bbc53c8b470a422dfc36b8dc684db0084031847901aa1a3413687011e9a444c7ff90610b4a590449b887311ba28fc1f990d684db1c0448d426596aa0d9c1324269a8f63eea133cdbf001d099659b8b7306be2d9a131c5ab05b2278212dd1cd2b75025604a85b1059612e212bc7a304b108d66838c1c83ef0a2c21a418f9ad612241da88d8825b04f47d340d98d520354353401d84f236fc007801d1de61d5413c8dbf001e1082021c33b1e3d007600e8279101604b420880d90086016c41f40d9831e04b43aa801d082209e46df880b03ee144c4a186891226036413c800f04b507de10182010fb62b9c8cf418f84f2202c00e812d082236fc0078755163625043ed831f031e4d7c12d87550d51063e00e812d082209e44058b1b0ef60f641eb8dbf001e1d5419d8256825b09e400e8dbf001e202cb2e92531baa07dc0fd91d1031e04b41d393610cb1063e13c8dbf001e3754405965d26be063a096d1d1025a1f6c1d78a6a825b5c4c322401d84f2098c380801d101646d411a8dbf001e04b4489979f26be096a096c80b04f2098c8da823503f636fc007849f0259007600e82638eaa606a00ec80b236a07dc13c870104c609c413785870036007416083ba84c709e4380880b236a08d40fb8dbf001e217ca3d826304ea00741dd97790259098ea3d82790e02202c8da82351b7e003c2ea812d825a096e2668f3884af156478f404384e225041d88b8c807b00f401b80431cf1063e303864a827f03ac2d588dd244621c40048ab88267096c9ef80ef82660d74318824500b604fc077818e83bb1384874418f87d60f0486e955921b103be0ee825b06ba091435289cd053a09a412a81330c620dd4ba598ad280e295c06581ab0c92130c0c783212c3a0ef41df82a514b20bdc433889524d220ec45d82a328de019407784a519ad0776099835d0c624a9a0a6c4a503b904fe099805b0de104ce12d835d0c6209141ba801700b61c7c40482570c66098c132858f0b0229bc36886c30d7e053426181332ede471c41b853908f20efc09f879525c22532099c13310120d74078426586ea005c1ae82451689098e1ae824504b604cc1ba82a3008a202400b89cd168a3a7c49280f084b70914352835d04b62024318824513da1c4471e8b770b721c445bb8375002e27345a28ad10d861c5212dc35d0c62372a12bc6a5048b181c1ae86310c16372a11ec44900d1083e0a496ac83ff035459541e38cfa259a0f0c48f176d07668028ee30a2a419a0e9cb79240d06a6834827f224d069e264948123fd0236025808d027906268528f750596412a0c2c02105d9060e55b858c82fb1684145895a82f351ec1374177ae2a2e6a0b9c913281a0e4a0a1c86f0af2206a08ec03f12ee21c494e886911e2378c895854523ed046685d8ff12196223c7c94115a2063e749c389d9080d042648789f481030204084844b01ed04263d983a0811b263c0bf804a81031ec4c6487b30d86091c2de8081065a0ca4c7c80230de6023424040f588ca14b2051d8490de502062de87a70f36091c55686c32cd21ecc040811d0286008c2de8247143239c43d9848081031b0c2de87b30f4e091c2408081140222145ee40818f661b0c195848101ea0f741d385bd2cd2016c1238109143202040a18f6f02ea1cd428280a282131ecc361832b0b7a1e9c3cd82470c86277c56f410783863e7207ac5bd0d861ecc3d3879b048e041c28980f4820f0f741d385bd0f4e1e6c3618247020e17fc38c85d9140228643808f6f0efe2d1c7a491091ff6184c84541078d8616f43d9824701eb166c2368480819f1c0462640c586fe0a6a051d659168e3e72046c7a70f36190c50f893a81031b0c12384851ce216f450c407786ea005c500401985e20064506405b811a01fc03b8a4300b62a1c91880a307be0204b3986a5001e37540678dcb2182031459a994926be0af2067c3bf002e1bac37489dd143e283459a9717192630aa040d23100b6290c03b807f011a59cc051879b0f4e0f7c007877f037616d43a485ff1b96112430780690d4e53d47b78080814748c402d8077011a59cc007807f14862a1c0518dcb1b123b3c06780c50b6a11246e886c30daa18741d48068818b43246ea90c70d4a100a051c07f1006028c2ab8a2a814701dc046800f2462016cb3987491baa1ba403f8803150e005c3758a35148630c4623805911c50276ca48c86811b290c03b923100fe08ac02d809d020e031410980a3034e235c07189b71ede03a40d696950119028e04e88d700b61ecc04e822b00fe290c0518f6f142218a4a2b40a380b61ecc115809d020e031452187d100fe1f643f080a30426069c0d6969502ca06ec3a18fa11ffe44341508108818b080ca6a87b303bd02762ab8a4302f604dc09a822b00fe016c2d49449013a0314477919903c606b40d494e101ea5224a5885871256515a07acd610e8603d2062c07f00ee290c02d8a87002e48c43d3879b01c6073c13589b704260c241ad8f6f14aa03a46188c8325a222ec9348b3b18f63214bf68c7e813b04dc02d85a92892) (ReplayFast.packedGroup 6 0x45609e805b2b11041e2b68d9d1ff502c67a48121020e070488295a121a500ae877844f21c6440c26b81051db201047fd823b0b62066c288840701623d22013d0e32206135c082844f1db2176c0208121221616b43598ffb0476009c2bf85b321de101c9fd8ef9022a066c163977b04fa0c6c869808f05860e9c8564027a216440c2278ed921c616b401581b31ff60d7435984d7020a176c9fd80271df22f2413c827d00d6495c18d92e9215a0cf41ba834316c906ce871910309ae041476c8341218100ae38f8755005643020acd1fd2215052e13c8ed9006605ac7fd814b21c62564438882902af556c877414b86ba112415141458f5e185caaa413baf864b740d8409d8cba005c04e8145027614b20a2c09d0ade1ec43d786e90d7a1b0409d849b04121a640c6816e827711d4031409d8f6255ac3d8864d02761ba404e413b8cba193400b8a190b36079c07c409d8042016c2b7865d0d864a8404e849b0412307458a83c709550276010856f25421b0c36086bd00b61e8c3d7865d08ea02749fa8627176a06cc86b87cd06c5027695086c100b6018c010813b083602745da90d721721f34550413b80b61b0c031802103f2307409d809d254e06ca09dc0632ad5045e2ea868a81f31e5c12b40c1950e018c0248e49031a2a1c03185bb08ea005c01080f9133a14b4bda96ef1846012409e94e915823a7c71b844b1286007c0ea956f1032104c4fe80c1141609fc12a834b128e116424a888a81f32a1c03185bb0892012407c818d057903e60c698ad139a005c09d80f8809b1254445804c81f30634060850714021d3433986ce818306344a1850680df2a1c3da814b0f5e1984326865d0cae11e42ab806f15fa0ccc060827901e6007c1e793f5064219a2060c3330cba19343ce87b502961ea40378adf0cca2bf42ab86570cc22a1c06087af0c66045c487801f01f22aec17385db173214e40748bb502aa14ca08bc3330cba19343ce87b502961ea40378adf08ee195c33080c115f6593c33880e881e7183455d406f8f6a045c3ad855708f211dc2a886570cba19343308a8702961ea43ce87af0a721dfc03784b314da009c24c84cf01e64b82037c11708f215443da87af0efe01bc7a4910b21c6610c881974d1b52140caf6406f8cc219943da81170eb6155c23c84770cae2a1c060814b0a7218cc03781571426051413c95871aea03cc250877882af055c0ac808b08a1056638f8c5d248609920abc27906da1c044e184ce80df045c2ab84770cae198454387b50f521e743ad850516fe1284576806f09362c9425582031095051628286d4822f1ed4ab580c1028a045c4f641558ffa15a49b18696828b195c32e864d150e1ed40a587af1c76007a08bc7b5150e195c3d7860d003d03063da87af018211e485d90b921963cfc8a7960d11a621cc4cd8ff081e7160c5a383cd099d03063da844f150e00845658d6f1675027609e965913823e4a030c6f130063e9a026c3cb168500be85c81c5218900a6014851701e6018401497f70a2e00bc32082d48053013432080291f260cc41a680c104f20a5c04e40c182b205840aa80c1022e013401486410bb616dc36a8b2d150e33cc5dd8b57189a33bc2fd807c822f01842e9860b2f2e09d2060c60700c2174c3068275069a63d42e9806104ea0584026802f0c8200a47c9815503f2051440781570182049c08b81e117f2337c3fe91c7264215a448a89090aa63372060ca87018107861fa848f022e058e543831482af2eec0f081178a72112455240c1862a2eec6798c4d16ae1ff4578409d9d9e429c7f889d721950136224802f0c8201840fc8201009a0584bfb85171342496416a404d8c82018402697f702aa058c08b827900520b6a026c159013a54142da8749069a00a4320804d07524ba204ec1592a0a00a4320804d05a100be2e98061005e182c13a834d02c20cc40148641041207e412a85db1fe2429c3038449217602744439591182e430a04ed0a71fe23e4c865831b00f900be32085d3005e1d240ab86e0805f0554320802900c21124017834d13125fdc27d804d84f20b6a017c449005e16cc227864100523e4c03085d30bb602749e6931b1512420476790cb214e013485d409d889200a43208279023100be227802f0ade03cc32085e0805f00a4320802f0e9265242248d40805f1904224802f04f22eca017c4490ba600a4030864104ea1b8436a816102b22cb404e40298ba6018417693cd02aa1904017820926c20434b028275116a00a4060865b08fe5fbc46684848183174c03093cd0c8208249b0827506a2090c7958a61074500a604780ab217e3b3c7f890bb217a00d42d884371b3a23240148ad8805f055417680c10c82018408696050ba609d41a68161059e16cc4b88581258e1674017833105e6405480e9007182e10da179c2532a4e21a488f858b22750b3e0aa82ed0c82018408696050ba609d41a681610662090c510871f0e923fc485390bb21962284a9390c3328620c416740c182aa08240fc80c085db19040abcff104f211246a6415582f60bb432085d32cfa09e40b28f9302aa3fc486194ef219505562e9967d052e1904176820103f2055434381571f26182c9c4816508921324a3d84cd0856450a176c6410ba659f40fc8157041205ec443827908920b6e7f890bb1c3a4fea16ac2790042))) (q (ReplayFast.packedGroup 6 0x840248485040a004409e938900420ba41ee83e3077e005400985390aa206e49c480450092004c073898f0602225c16240e7853601a42108059023500463f4801300922e84174889718fa2a1c09e82a5008a01240098011031a263c073830105660a6c21080691121066e02d813c82fb1214466847e82db17c40b640db81b6005c10b4169807a3a0475580311e5900fe23e847f00de156201cc039007e00ec79240399e6200e47c0416790121c2a0acd3cd2f0e1a82054d4c50152084a0abcef31692009a0a5d7c313523f82097c67f0cfa5b0a096d6590259048e5a38afb0e02389a08fc05b03761a944e68475277612548898f4d1ffe431487d82890b4a278208ad79f093d0446090853903861112083d15b204e0b647ae40fd8932085c0888e28819b14b424d86c10d86047a063c583024e3952058c1fd12ed027e3a287a52a3d009e07e809f004e03dc0cd8106813f066c7ce80f7013e052c860409f9f3a009c08a80f704f23fec04f847321f2031c88586c10e9a558c8848f490162098a063cffb03363b6401980f704f2009c2568dfd0b5e25dc434886b1026205c224910721de03340978aea813f3e747fd80f704f2438c04f895910e223440ac90e301ee09e44ac886d127a0a5482f8755004e045436095632b42107c88490d30efe0b5caec90f912ae031a04fcf9d0336027c386411581ee066c08a80fd0545045608a80f704f2048c87197c50c5d048e091910b0e9a009c098c5bd0e69048e09180f704f204547ce8ffb12ee21ac40b8869102616bc88284df03363b640198027095a37f48778449220e03340be812fad3653c4add957f0d621abc39394ab0cd60a3a091c1151f3a441426f8156822b03dc013819b01fa041e07082a3053e04541d2910b215a1ad406640fd889203dc13c81a281ef00ac07e819b089203dc0318ad9034503f601584491c61031e87784e721c500ae01580fd1f3a027e8838ffb0b4a08ec0cd8f391db243bc02884250066009c2568dfd1b5e209c575886910e221ac10f812302ce204c41488171022239c063809f012e218a07ed107004e066c76c8ffb1e7200d407e90c1020e438c877816902071cacb4d40fd9ff600ac0d9910b0206012487184db220a172c8ee9526819b066c76c91071ff636bc435881710e220a443488130b4a00d411d8f39004e12b46fe90ef05c2209c21295af2b7655fc49188e70e421c9c33786150c3650fa015c02b1f3a033407e9107004e3fec09790c1026205a688585bd110104c62d2819b04023b62097c02b1f3a033407e8049020719cc01340fd83361c32066c0cd0892438c0cd81e0819b00ac7ce844921c6009c525910b1ff6528c4698873019a03f486998911e9103f60c6813d0b9603b602d80c0819b066c76c90e3006e009c884921b21a619cc2e583388057066c76c810302d643040668755004e3fec22490e327f6495c076910b0056066c7fd93fb24ae566c0138ed922124e1c04c8761215903b62e982430d82107c37085b5306e19445bd40cd83363b64081816902ce009c2568dfd220e3fec07e884321de0b846d788270d3621a440994f12b7652ac0668903120e46ec430809301d9040e013819b1db200cc07e8843025e040c85684c90262495c3b08ad88263140c5d140fd919e21bc0cd8ed91ff603f46d781c481fb528c871404f92de4ba2015c8db2635009e881819b1db200ac88586b31ff600d42d7804f1f3a041426c802710d221c443788f1253a23444a284bb02623b042a2910529fa438c23c84730892442487c89b105c22bda013c04f1f3a3fec015910b033625dc0138f38809f066c76c8ffb03ce441c6d781e7220e00ac885910303363b64434887111a2013c27790e2809f23c407e8241031a440c01581e7009e066c79c8ed91ff600d488586b308520af4856980f1706095c88284bd2c7e378c87c878908ea442212bc18d057a42b41ae819b1e72441c7fd85af047611e42e5910921a64e1c3c5839b0d2a1c9c38b8abd0cce4f0a120c02b03ce441c8858ffb0b5e066c76c90c104032b144358817051a43ba027c19b1e72441c8858ffb0b5e3b6401a823b0d6610a46fe85c7009e080402482411c924304562872b0bca21a44cc86670fe221d4491825f0eba18d419a943e8483013c2e3910b1ff616bc01a823b0d6610a48568daf021621a4408887501fa248c047825d1706184415682f1072e0b1484542018336441c8858ffb1db2438c26a831c83cf00ac881910b0892438c26a815783362a1c0ab41e19ff62b649fd4157a1c63fec9fd959b15b2018c4d840278892009a015c02b2206066c56c81570892068a0abc19b1db23fec01a8ad92182441c08390e30b7a43bc0f09469215a247cb4d81e715d500ae015910303363b640d98f9d09ae041426990e3220a16f422495a112fa441c7a480b123ba42b47fd8f3910ca0904572886910e220cc9f9847321f100ae0cd8157040206cc7ce8f39089200aa100c15703362b620abd10303363b640ab8f9d0366430432784490b7a441c8778ffb054600d42d281e128d231d48568aeb04a2079e1b495a283c3066c76c80350e3e5a6a0d9c18d0229055e881810503363b6401981b3218205ac0978841104a055a0d9d1030c5e438c0d981c58892441a0d9cffb0b4a02c4b66419b8896066c36581a28337112c227810721c5) (q (ReplayFast.packedGroup 6 0x18c43c811902760854aac8324803f008400e80630c66126c24c80df0d02007c533887908a200ac04289cf04f2022c24c88790fb62bb400b802d194a2052016c49910f211f429c87e109360824016974d02dd00b624c86650fc2126c10481fb04061a14a3d856f06ae1b1c050968524865a02015c7db0fa602fc5558450803f126400f801d00c6016c24d87b504064dd401f401d8042005c2dd847515da126c24c856f0a5a037c3f087d3003e5bbc21f802d02a2056c9f48027003a07fc224844b0e020a7c02c401d804211d4224850700b604f41f4885707d20e140158123003a05dc6ee4151802e2bb4016815b02a2141c224875682a3126c02d844b11be05d407e401f8042007c2dd88aa803f008400b806302a20b9c509801f08a2022c05f41518b02267403787e4826f152c15780b5039904d678e8f5309c23d0a08fd11b03ba3e8a084c87902cd041ea478bc523c103061f08204814b0304052938900420ba2060c0a5026a04dc11580c102a2073c10240c1820e042405282e30182550c24041098456029408382ef0c4a3e52083c0a527120084c2c80a48183063405298c3014a4e2401080a507b60bac282805b0de202940d58109026a04dc1159389002e0adc50785610f2610846c882c72712005c0b290cb103a0cbc2ce81d8814b042409a813704564e2400b817b014a063402d80c1035614143ea86f114aa041c08f8f6f10b229d42b0842100fa103438489d2823f1bc4b2b80e92195041e1eb94c0818302940bd8135026e08ac060821313221e0c7b7813502f60634083813704560304109899100b6076c3c180a50376047c0c186f12cae321c84b9151229a3d64811854707f9060e083805b1b7e0faa08fc107026a04dc084817b045603041098991031a016c1f581831b7e4d0cc9f8c9c820f04240bd822b026a04dc060821313221e0c02d818d014a53041e090b91ede03a2060c18d039e53040d681cf03a2016c0c68109078203040748495226503060d681cf03a2016c052833b020d0296121822503b6016c0608257048608940848135026e05ec11581cf0426264402d9389002e295405297bf14ce216c12e40a5848608940848135026e05ec11581cf0426264402d9389002e076c4ba85050de2069c4f4879313e22b6c50780a526b611f4131811f04bf371caac84c6834f090c1128109026a016c4ba85050c62095c0ed9389002e097c0d38e5f04c620743298d1084c74314ca1849484bf2c0c975833b103a43120c1c1cf03b6042411589e90306216a12bc1090486089409a813702f608ac0e7821313224e2400b8a550b0e216c32482570892097601387011669095e3248243044a076c09a813702f608ac0e7821313224e2400b805b0b0e188c2bf89393132163c1df813b04ae0f5c5044257826a04dc0bd822b048608940e782131322163c0ed9389002e161c311857f1272016cc4c813b196e192452a83bf0c662e146798cf716ae19b429e9242848705ec09a81370c4a034a112c2252712016c59080c0844b08ac20b8671021203a402d90b90782141476596572195042608480e0840f337c1e28cd082a710c422841098c1a022c305938902f6054c1038109030b1334013410980b605ec09a813704564e2400b8a55093e1e144c787c10b261f9c0d68109030a0132103c05b031a1124305989b3186076c103848482a74e2400b81530e09085e2c0821681e70dfc079411d89a20472110c60b097d082e3e7878083ff2f5c57d41fd8c1607fa0f7c7ff044103be10480ee825f0dd409741d7802e4e244f3406780ce082a0eacd170545009601283ee83630c6cb2441978a8207ba0bcc2e50d3105361ae8930821f200c4f7410d8d721182084c2c70e6503de33f819681df07e42c240a197ee303c6ce80a0808f05345864045808e062c22780211d3e0112061c315004d011e0c5813c808b02fc13c818b008a112c061829d00ba011c00b802d021e043427994e900b603bc02980f713b62914bb78a2d077a55bc5ec40f780b6005c02e8053008a00b408684f3031653a4061801f0a0e524c27f8a2d0fa21f649a1956e81df005c3248653139a04bc29581fd0a0d011e00b802d050213cca74813d00b607540eb822f08fa188c4de86712c5a0f045ce80ef0cc606c402340c38896018a05fc2430212089422780870896188400780f7315a062c28280790a0609740618fe11c3e132405f40c38e02059406193f502f20692061c0c30992336464a825684bb01f412e93f509923f8416d83250e56085212ec81d1c3e3132121c44f010e112c3108225001e03dc0c58243010e0c54be184770ca9095e7c990bb1fca430a084cb95044a188400780d7298236fcbf387ab30ee5efc007818b2fce1f449c480d70896140c07b810925a6090e85180588213003c9c480d7021222dc9a984c928f614c2120cfb31b360a244c3421f8b8a087a112c5b9048208945ca8e46844b113c330800f048208949c4870101ee027459a4241801e195cafe42258b72017400781951ac6090c2c4821704e9087e144953f1325085e2c786c31a190806bb28f3e83fb0dd400b8441160d079e7a38e7b1e9e3d147a988830b4255fc8e78d6a83c3113c11e41c587d6016c1f441b988f203020d1c4a90237132c66f40e78436089458c40118fd2081400881db06710046676813d2712) (ReplayFast.packedGroup 6 0x2245438021014e11e423a870101fe2f0cbc38f1f1106006c20c972b013d03fe543802101de195ca0683f281df02245438021014e11e40778b350b0629e438088a3022e27ecbdf85211406153478f40ef950e008405380ef0fc21f4c503801c81df2ebc053408981fe03bc5438021014e005cc5381b9087e11e4044817926c24a140fd805f0ac5022607f98a7014e2a1c23a84a108f206e4044814f03ca0832044c0ff022a629c0538a87004211d42508479037219fc5e589cd01de1bc4542853507e6629c0dd81df03f608ac8ef817306620d0c095840d061a2a9c26f8088825739dc4418f1f107a229c15480eb1d22137c5f441158896029a07fca87014e11d42508b350d962a1c0538475094229e459a84791e3e03fc02d85490b0503fe2508ba881df2a1c01080a70b765fec23a84a102462cd423c870114f2112c4418f1f013e308c53a964f00b61524211409f8816131c04f8ff91fee063c7f4409f8816029c01382cb08ea422404f8449211d027e165828b1046421a030c77f00c101ce5df8365198d0036a3d826f00be0452005d657025900160058847000a138402085c3001a42dc0bd812b01fe135c0a28873024201cc857844f017e54142758041086240d404f89590d9606a413d92e520d5027e21890351fba402c219922480e7113c07f80730d825414b4a80ef09f2027c807912d12b24b94365890c813f1494293800f032206540bf826b15aa15f404f4073889e44a4806895925ca1b2c891400b908e001402085c3001a135c857882b10e6010442385c3028a001426b812b001603fc0bd800d09c242dc85886c12a0a13e403981532ac6060c3c786f50d1a156c0eb816c8307071c75c8ea12b423aa45e6828482a71d343a481cc80e7211c0028041025603fc27085c3001a42dc0bd814521621b04b4a85252a0a13e40e88152801b05ec0208847025603fc005800509ae0514439882b024200340c181a7035a076441781cf00e61b0ca82969509f21dbc3b085eb0e9216d44da92e880e725640398eb483b31b0c26b86f52b1217ac0e341cf88623c34961842f050e25620d3c00d0d8605ec0208847025603fc0d395052d2a13e429281ad039e07463c786f50b6a26d20e7c82b10e6211c00284d7008204ac00580ff001a060cb9e81ad038e0d0c6ea41ad905621cc423800509ae0104095800b01fe05ec0068183086206b438081c6834f060c006817b0082211c09580ff000a135c4398821034e5cf20e6cea1038f25640e341a78d8610c419881a7035a07344ac959d117e5684acb8ea905ae3ae20e6ceb31fc656c482241ad8f1e16d44be8068834f0d0c7fe89591db60a1c8614183830605ec0d34183801a05ec0208847025603fc00284d710e63ff44ac8183017e113c365914725ca46220c1d59d059a0b5c9048959089e1b2c0c195bd1e75060e89892e522b102ee244845a801b060c0208847025600340028835024210c409a84e1008202ec5f78ee2830705ec42380050306069e2648503001d060e09084311fc105ee02088470256002c00284e10b8621cc090843104f225640bd81a7216e3f8427084c909d6265c82781832075069e439827912b2069c4238a2f0009069e0bd887304f225640208847025603fc00585c32a0a13ac0d69011034e402a0d6c847008204ac07f81ad0d8203bca828be12cfe5844123808100b64af45c9819110b21b920d6c17b10e609e44ac8041108e04ac07f800b000a135c2e1882b035a071e02080731d6e3acc2d1950509d6060c75641ad89ae138402090b7035a01cc78841ad8082132427580731e323c040d3c5a3030717142238813119262da0bdc87304f225640208847025603fc005800509ae13842e1882b00e6113c2fc860d0c0a10c475d8eb31d4a547cb4a98211a0d051626e8004805f182c3068a870042555402d86d9002e05140bd81390892060c0d387e114261b0436181250e7a3e4c0178bfc834f182c3068a87004255543d18a628307182c3068a87004255543d18a63150e0084305860d0db255540bd81390892016c118801704f21f8450986c3027a49b4ac393f52e4e0c0c1db866882f71124053413784322e7c930813682df5e0c76f416798da0db469c415b97122dac1b68b3282a315fc2c786230a5904ee9f880a52c0504463a4850681db181c3058b2b23c620341ca40df811a0354177408d889217f406a807b01da113c3aa811101be0dd400b848508fe141c2ac8aa9174214a4235846902be5cb4046407b8cae176c03d40ed8bb603b432b807b9476112403d40ed81ae1d541ae83750bb603b2088c5db06ea0d7402d942b0eaa03b606a8d61190601f459d96572f8d037e013835d06ea03542248d6124e6217443e84850a72123a03dc07b01430c643a5880514c663241778d6106ea19f40138b3b094a3212042d501024901ee05384790e9a01ec2248a8700423d3ca838dc521b204440e38fa301da2f9a03dd113089a3b7401390f1150e005c23a807b21f6208c7a6407b8e9609e408980d50b81018e349802680af085c6b1402d87ae60c2015c01f0c46008400e8a6708a2011400e8021003e188c5338451017e11dc23197bf00c600ac03d8085002e127c0fd8a5b28f615bc02b82770d8a00b401fc3f302f100b604592550a0d00ae00e8021003e188c5338451017e09e423b8463133a)))) (q (q (ReplayFast.packedGroup 6 0x437c01390eb08a2003c13c80dd970e3d0a06ac6a5001642ec099813d01aa3e5a043c08709990356228850501aa09541ae89f481ab114438f80d521d2437c85d85c5019503564c29058819704844bd94211fe902ee0548470816327b43f097010baa0532056c10b0d75028e2b783db04d1026e3c48456812726e4a16928a80bb01741aa405581961b4a00dcf5100160802003c44b1dc6028c23c80071d22137c76e4007814639dc05685af04a221a446a800708f211d400d80d5012e015474e8e9b1d323a5428580ba80ab025c21385af04a221c494e886911aa08ec005809301ba3bbc6bd8efd1e123c34244810523ee02c4086845d1022026c0df87230e52186402a933a81bb164476d40d59e0a3a5c08e8f028037028c056800708f211d476b800b1daa025c2568e770b5e0944437894510e24a7443488d500363bbc6bd8e9d1e12024c244845d08b615e430c861b0a3e1b8c45c87230e5224b200dce91012e39dc2d7825110e22444419929d10d223540e1898d049638ac00d974d0a12116c2a787871955006e1638ee5003612242b78ce4815b028c00384751d5e3aec04b80ad08923ada056c4791d6a3a3c26f84751d5e3ac400585a11d4e1cac75685c5015a24cc2f440ad8b8a122410881008147001c23c8475001611240518ea71d6e3ab47588eaf1d763ad439585a10b8a025c24485e9125e204c46a844308b613ac284850b2bda3aca051c449000e11e423a800b0076028c7738ef11dde3ba477585c5012e122448f886910262354221845b09d6142428595ed1dd9028e003844908f211d4771803b0b5e0944434886f11aa25140518eff1dfa3bec39580972a7215d42bb845f1ca6150436f40a3807616bc128886911aa204c0818f071e263c2c04b848908ba116c2ba85090a16110c78784eb2bd9001e23a800b1d0e3a3473c8e7f1d0a16bc2248e890e563a0c24480070205028640f9646810b056c25280d480af163c07a402f814211240178485010a1d2402b86f10b6a02b400b80a10c16028c06e86bd0d8611242ab8ced0f4a04f49fa80fa810b028c05087490b6a02b400b80dd0d861124017848508fe4a6458240578142028c2278449005e09e43a480e302ca015c163856f1cee5dfc7b18983231e556c94c882b010a0a0a02bc0e30b6a02b400b80a10c16028c224874901ce015c681849f0fa603ee13c993b1526009c0d1957081cf038cafe80ad0142182c051947b0e92176c1ae838300b61b4403e82c101ce1cc2077d68509525a02071c5b5015a005c05080a301ba163c9a8844f2b3e1124025815f0221037607a823881470284056860b030902863c780ad002e1d242f880a102261fa407d869f0c922f3a050c5f10892113c05680170e92028c2c786c301422fc44f98bce8143112405040a38b6a01dc05140d582ce347a069c99517a502b69c487490b6a1bcca2b85070b2e1b04b7e852a814f49b40138fe10349027ea3d84cc813b174c305967d048a00a2044c375002e289c246405d80520d5a026ca1f01c500fe1338e908073089c19f4025887e4fc2010c0a52595006e73e8ec905963a92005c00b0036029c010805b08f2009430589cd2d92009c225833b0ce9006e23a80a68017008432d80250042182c1ba868d014e013423a8039070a0e0cbf497fb0372009c378800b0896079c06e81d500365de46ee8e93081500e60538021004a00e422580dc8073008401c80a7009a06e423a837508f2009c1f98499029e083201cc0250526029c02681b900420dd430586790cfe11e401c972700365de401f403986fe0df4ba986f1007208dc200404d8cae00860108026803b027400e4021814e2a1c23a8021003e1332010ca8700422b0404e84cc808717b4052817480730fcc338800a804b009c54380a70042009406a841d153200742664025950e0084053803901fe1a34021847508f2195c0dc91c703ca009406b8411281a003c4db9589013e30c2012c039014e11e407f865703722dd423a8089150e00840f289cd238e19242dd8017004a20245e58a310cf60134a3883eb03561f5451183bc809b029c2dd8a87002e006c056885917aa2554674823e804b00e4053847901fe195c0dc8b7503ca471c3248475087e2a1c010804d004a008c0698394809b00e4026822b072901360448a87004251c405380ff0cae00e423c81b90de22dd400b843f08ea01744e693bb238e010c2c9804d0a061d8c3b9840c809b029c07f8657007211e43788475150e00844e693bb0d1a003c026809f813e079a02ec67d01dd010e07f8039150e029c00b843f08ea11e432b81b9139a1c049dd8043001e01745d840ff807202245438021014e16ec00b847500b65efcb7781b9087e11e40778b3517521c049a98f1e81df2bb45af403981122a1c01080a70b76005c21f847508f200e407781230ce20daca38846f0036008c657870102ae2cd450c86c30fc903be54380210072029c23c865703721924044847501de22349ce82bf02f103be07780a70cae06e401c8479011205e4543802106d63c7a077c0a70cae00e423c8a870042246c61290d68073029c23c8475150e0d741df80ef0cae06e407f891b1f423ffc88990fb0072169408b811521e22f2c244807d15f631b459887c718e1045e543865704da035c0bb41158d1a2f0c8788edd1116459207fc0ef0cae) (q (ReplayFast.packedGroup 6 0x2c09c988e807347d40f68038811b34145458a8f180204dc668406781fe3e8a023c01b131500a6224844f00d2182c2f88503008e019c00d82710052017c4ca80f7156213fa033c449089e01a400d85fd0be2017c48286c52926341c36681890cf21a9c406846900ce06e423d81c702ce22ca023c449089e01a400d85030bfa17c4305850100be011c48294931a0e19e4353880d1b95011e013801b04e249cc023405fa7160114025c0a90096017c06b860b003617742b797ad011a0e3445e80d88153182c595404b808a006c9d98b2b044202b402980d90b1e17f40f1801b276602a42ee867d01a6012c0e640d98bfa03d40b640d3871a0c8c0d740a980360044352405f803603b435240158bfa17c400a860b0eaa0e5440680df01b219e468391e3132a104433b84490a0e5af40b080a8802b1d54305979d0ced004630580d306221124008812f0c16113c03485f10c0e03a402f8015090904be22480110c16113c03485f10c0e1654074c44902fa09d2069c5f10022182c2278449101a49cc069806904e24f3402f815d0b2a0b246de40d3889212142e580de802b027453e40118c16063459580a524da182c2278449031a01a42e9802f030e034c13995d7002200540db820308fe58549b04015805e182c224844f031a01a4052818701a6575c0088015002611fcc508484802306344c781c71ede00440748df681a7174c305926d0282182409d827301ca04bc0e380d2815311fc15580a9034e31f413540ff8fae009a00bc01701fd07f6543894c809b005c026401d950e007204fca87013d015e00b805683f32a1c2af4085950e0212077ca8701dd054600b815081872a1c0614047950e011a015ca870055033600b80cc82db005c0b640f5802e03d20f3ca8705810796543873683bf2a1ca3e41dd950e2c220edc017047107665438b1c83af2a1c331415f802e057a0eac01711e50746543839c839f2a1c1c341a5950e06920e6c01714e5071e5438a7483872a1c5e041af802e06ba0dfc017113d06e600b8cc4836b005c29641ad950e0fea0d5ca8709990166543805883532a1c70b41a7802e27520d1c017127106865438ac2833f2a1c528418f950e278a0c4c0170eed061600b81b48307005c514417f802e28920bdc017143d05e600b8a1882eb2a1c4d34173950e268a0b3ca87046d056e5438b5682b32a1c5a84157950e2d820a9ca8716a5053e5438b4e828b2a1c5ac4133950e2c2a096ca87165104ae5438b3a82472a1c5a6411f950e2da208eca8716e104665438b5c822f2a1c58c4115950e2ce2089ca87164504465438b90821b2a1c587410b950e2db2084ca8716e504165438b5a82072a1c5b74017950e005a080d0bb1fea0a1c76940ff901228d207ec04518a503ee6d7869310da21ac49e881717d5029e2ba8d8480f703ec02280d7100a0dd400b801b00f603f492981f903f603fc305800f00b6201400d83750f4217fc22485fd047a4cdc90e81590d4e47440538679046903f61ba8017003603f407fca1d243103f603d84110c16035c02d801b153a20143d085ff2da2154429787550a0e0e4435385fd2c3601da03dc07b2ad503ee017804481cf446488d87892225038e39592aa81bb11cc7ff40cba0023f6c8018ff50d2662ca003c01b150e001a063c805066d02b622480448133138404c405d80364872029c44f008b006c352404380364eca01ac505027900960138a870036133200fc01b150e001c013401b819619243298375002e002c00d860b0d3a113c34f81e10be207f40b6802f0bbe1c0c00f8d0d2cfa09d401080a6803f002c00d869f0c920dd400b816d0d3a177c017865b0c16194c0f085f101963bd43818607089e195c00f87d904162bfc4ba89c900b9007e32d860b0d3e1a74324865306ea005c00583a315be15cc1bd8397214e3b3c85d90c312f2326c056401b81960dd4346800b08a202fc0228279004e006c23b897b004a007c7cb8f99140a3e8a012d0bd218e281485d401f803e3fdc6ce90de803f007c502911313ee400200fc19f21d2087c7fa401b86ea640c005865b0196114402280bf04f2022c00f86570de2069403e8633023227fc08f81332ab2006c096820d016a278a00fd9030196114405f827906ea01140058035021211f46ce89ff034a53e4517401d98da12945994007800e13343f4801c800f1fa42dd96ef08ea12642dd87e92f6a5bbc5a38bb908ea16ec1638479003e5bbc266849d000e2dd200fc449058e11e42dd97b52dde11d400f888d24761bda00fc5bb08ea0b1c6118479003e0094b7781890086126453c404388f226742dd97b52dde11d4005849903422dfc280850508962ba406389270bd63f1429b88231f95007e00f800780862a1c00b80490b76112c23a80fd000e133200fc44b003e11d4029800788920dd4346800b1baa35e45948027000e03ac0f3401f88ea014c543801f0309014e06e87e9019611d425080530f5e1ec46e7817881bb032c06aca870309032e224800b16c6112c6ea8027150e11d4c81846680a71fa40294087810e009a038c897113500d628280e306ba035487490df0b8a009c38f819f1fea26942f4892f126a204c41480cb1da60a8c02895bb006a314c253807081971c7c07190e921be17140658f9706ba26947fa8027150e011406e90ea81c742ec7fa90e90016) (ReplayFast.packedGroup 6 0x6c224847300121a4c2b88be31e3e029a004c01b003a11cc01380150b4e271c1298871106620a422480490da23b7c8898f4f01ce2f1cae2921101b206ec00484d1221e19ccb918dd500d90076013801b08920054240801d0d26388200ec01100b2322c2e582ee8037005400d8ed31e86482443888331b1a009cae281bb1e863b4c013813f19da040200dc01b002a53fc00a8e7b1b3a0074a9340298ade585200ecd61050e172ca4b401b807a00542d3801b0872566c24188cf058e0b646bb8d61128a31a41d3809a8037136c3b29526802b400c00a8ee10036062c007827908960072010d62b0909005687a9003002a44640fa88ac802b43d422490eb006e00bc88e85ad086e234c43988c90bb60054013801b20060a1c864818d1ea202544cd8b412122436c87f80ab027a028c038401b8022006c7708029004200cc88c802f223a43ac7d29003111e09f4832827903621d5402790b4806700a4875900300363b146ce40298036400c2248f17054244647d28ee10066247c434887110d6009c4098829102e377c87a4021a192400c01091191f4a006c770816b01d243d2010c01b1dc23e940b5802f223a52fc02890f48037006c225802080373e942258195089e432488c801b11a6400c43989928043003c8018279003b3674875401ba1d63e9402091fd223a00bc88c8d3b086d005688c805121d600bc88e85ad03ea594a008c0450022037c00e816d01ea156c00a80d70042006c1cc809e803b00bc01480a90042005400880d706ba181c2ed802700be010c06f8503003a0efc04040298b1e004400a805f003611240c08193017611fa008c449002a004422788df005e00a400d8607004e017c021804b26c22ac40298fe10109014e00d805f002a004422788df00964d84558805d100a00bc28180290c0e176c010802700863ecc00e404b81ea00bc00881e1089e00a400d84850a720054303802700be010c1fc86b71fc2021495481a88053035c00ac01b002a181c0444021808a112400d8021008a0054022802101ae012a010c04500a601a4c848029013a008428340a98036031a04fc0d700960fca040c229013e23942a3965f0101027e0fe9725039d00760ef801d03ba06b40cf86ab0dfe64c46a44089808a00a42834087886a457a040cb8f021101ee13c877480ef1e2426f80d880df1a4c02cc2a31baa03f2026c7ef0dfe083c07681992fe223f4347895c808f0dfc13089f5015100e60138153094a12a466f805f19ad00d67b182d309c2628a012c5050a0200ac00c83bf002e200c01283e500f60f641f180c3004e070c19b803f009a00e429c80470eaa00d2026c18f028a05640828d7d0ed212bc9f08cd28073070c1df80b5095200e45df8cf9033a1f149c2403f80de04aa01ac01710061edc0c1810e804b009c012860d002e03cc282805b00320efc056804701ee00d401f8532808f00ac00b88030a721edc08e876f03f100fe25481a0804b009c282805b027a00ac00c83bf002e200c05680470356016419b80250e02003455d835d03f200d629984a903a1009602380ad0bb6112404f81e72f464b8200cc05b002e00ac28285010216293c3df813d05ea1dac00c814b08e610f401381b50355006600b810b0056293c522835d0f7e14e408b822c802f00bc00b801913ba1d34c0d40198dd61ba40bc801910061f6c00b8089004a23bc026805b006a1d3428280810e3e2fd4c7a8dd502ee00fc5c68f771f462c5c7c240178e72005c012817b01f1005e026874d0546375401a80890dd21bac02d8803002e1ef42208081003214140bb80b11f25005e00b804d0e9a0a8c6ea8c5300b61e6c3b88bdf2326367a01ac05b0069013603b844108960224026805b0a021414735813d024901de37586e902f201dc04340898dd61ba4044817900ee035201ccbbd020a33f409384a9016a1ff401c40898f321102026c0ff022e1ba4375805b10062ff466c804d077e0f341e18c87199e02cc0bc80250f7a14e404440b38c8609640f982b902fd022653f8a7b02b605e400c8077035632dc6798a4714bd013608b8cd900b62ff410d815b01fe1ba437588030efe00ac00b8cf302c603249cb85390a7e230c45d88c10f7a33c447492691292022412c804d0cca006467281e52f3602cc65b89b9016a167c148929481131c3cc40817e802f1ba437580770112005a07fc11719b2016c5fe8771199e0f0c3b78cf102b614fc06480ff19e5045e03d80c2820f1fe40834099822e026200bc01b002d01fe03f944c823b006c3fd4117808206f2086c01b0db1042e015893e8023006c00841038afe015a07fc01b146d03de00d986081eb006c4ca40918b4e0242076c7ef032d03a61458aea81373cf404d8f4c81b316ac90481432781012e224835d014a00bc02580c503765e8c0ca81d117a2009c0758134818b009c056c1a500be058a025c02f0892016c05286b7004e3f840d2804b02c502a613080c480df12a4645402b804e01bc00d81ab005605440eb406f80b601bc01380a90952045a054c05b00363002037c01b015a030c005806f003e016c2a493091e9a02d406c80a9021a049c09e8fa081b3152410e800b00de007c00d86330a0a140c069811d0216042444e91e1023e2454484847d08a6118c68c810281a7201c99e40ad8fd204ac3f4801b191612a401340a980b6))) (q (ReplayFast.packedGroup 6 0x15404c801d8de2274a00bcf6f1ac2000401d82c7017258241f8894f045e0d12003c001002a00ec02240018a0a0074000802b002e274c03b8449000e00da00bc5050de200ac017960b003a343c00a8505000200c43d9876509ba36342258027000e01ba000c02b0066005400b800100ca019a000c001002e034c37840178066005431c801d1a1e3dbc0008233006205941638181032a104c4db885915ce39dc5798055002e274ca2b95f30de1019e01b801d0c6618eca4c94971a1e274c0718d8c80cb00c4163802b1ede0194a95844908fd0196019802b002a18e401789d3003a343c0b28055089225ec00b4001806600c400e82c7038a0e5c000802f0056005468780b913a618e431d805501424c9a000c031058e00047b7800b021a097cca1400180ca00c416381c5074e00740b280672dbe00042b285d7006e1cf4373400180620b1c0e283a700ce0ebc1d6967d000206446ea8c4c80cf0a74067406580620b1c0e283ad074e00cc00e816506ba002c0c98181032a1e4400a8d0f1cee18e402a801713a6515c200806501ca0a7c380809a80c706940134007832a001a018c02b1ac10076015818b003a062c0c68971002a5264070824900c6030a011c03b00261bc200bc0330c761eea009c0310e9a004cc0d83bf1b7e1d149a18017005e00544d280230546030c31d811518ee2f946eb870680473dbc018874d0026606c3a293431b7e005c01782c704ce27d41f883a7075e63d4220830301e1004e0188017005e1d341638d611ede25c42828abf2c121104033829d2ef2020400980230156036a033c14d060602c2018c0310a0a00ea018c0311b7e01440188dbf002a00d4062403193a625fc6b08015058e0fcc018863b0f120272032c301080100d63198d8d006a019c26d80652c5618cc6b040658c661d9201ac6331fc200d4163806480ef343c2708d8c80cf18cc4e940658ade2ac2010c05100410176028848480ab3fbc16c8f3c80a301540288449000d01560288015001e113456682792c16009c02a805d13960bc403382d91fee01947ed40679e8a3ccc032d5db1b4d017615d8f4680ab009c02a82d91e8a3ccc0f48da680ab009c7948ff701a23f6a028c027002a0144017844b00de582a028c449006d01165ed863b006500ee013803b008704cc25480588077009c015805b027a02b404a81271a1d00c600f802700b612a4027401f80b6055a00dc0a700c2013a004c575015d001e228800b002a009c00381b30e9a006c00f80eb0062002434980672002582c2d582532a5e21c487e883308e6472c15a400981d6002c00a80090366002c00a8ff71b163fe423997950de2016c02e401f800e1d340d98f1d003e04c47a5401b80160054013816f1d4639ec004c2d9241221b449e95c30de1001e013800b002a001c76f8e7b1d46285c76a8ee30012074c02240078016009c00a8043003606347949001200a3fdc07580070b8a362c0198ff908e600ec0cd805080870ddc01380431e523d3c7a28883000e1bec6d74043802a009c07580431eee40048028ff7000e362c0198ff909be0372021c027002a07dc021404580aa11cc76b40438086039ca97804480ab3a4476e8ea300ee39ea014c02f011a11cc2ab85510f321ecc3d7853905de019400b94570052463c5f3821d0052114c05485690256245448480b50126015463d947b194e3114a368c98811b11cc22840118022023201fc011007d03260088a40818f00440774073802201ca061c01118a502ee0088206816b004464540b38022046a054c01110a5029e0088d1c81470044153409f8022076204ec0110a65026e008865e812b00440e1408f80223012044c0110355021600884a281030044b27407180223002036c011198d01a60088cd080bf004465c405d8022044a02cc011177d014e0088cf880a30044088404f80223412025c01119f90126008811880833d547fb401f802201047a684d3003e00540178f4f00c633ca020c0110b7a12b4090801f002a112c0178e7b004e3d3c2cf800708e633cc7a3843f0c2a3d14066805109121714020825b15ba22a43bf808f0d5a12c437681d51a79011623990fc808740047a7911b006e002c00a80091f46011403b8042808b328c87e40418d2618546b5896d0c7900ee3c486d70d363ffa01bc44b007601048638037003e005201bcf4f2236009c3198edf158a21c4419929d178e54bc004803721fa010e2399112808300446ea82a318a6009c003c007007b1a4c00a403b804e400400380150d26112c02c4037a2363e8c26f898c80670044679401d805600540138449005e00240b48ea3200a3fd47948ff701d64a1c028889311a6059441a89691fd2007416396290005007600880271fea15bc5588da50bc5006e00d844b11d623b40058015003a0b646c69499085a3cca00ec01b0d96112c476800b002a2c4c7a190e921be00ecae780268037002c004c01b0012006c00a85ab003a00cc771803721da009c4bc88d30b9220d414395c5219606ec67640379dc6112488d81f7004d00ce0d98011005e37541518c53002a009c09f816e803b004400a8f53005e06cc4418f4f0546018c629401b803a00bc224801b13a500760138d61142e005416c85ab2932220c34980590366172c4e987650f1203ea004c01d004e00542d389c704a621ac40b886d127a) (q (ReplayFast.packedGroup 6 0x1c7c01380c70ff21244998804f00b601c2002c00b0e3e009c04480490066003402c800f00e2029c4f28919109a05c406180050026058438d810309fe001c22885f903b61814b0d80c90469004e005800d0e3e141a002c00d001e029c005803300e2279448c88f90a921c7c0028009004e0224015843109d2139436884ad0eb229c4c1a400f801a002c0198049044e000405a800f00b6013c2a386d72d62577c472810712321be42ed805311f2058427f8007095a114421884e2801f0d74c61808e801b00cc0058001016a140c006807101820294115803914924c84027872f00d100360dd8009004e0224024802b00a60034025846330564e9c008400d80161bfc01989e5122a24249348919120215240248027094a0224000854325ee346425787c908a6260427a84a103e20bec02f400b801201f400580391356002403e800b007260a402c8049073e030c0358019009e089c0368073028e00cc9c682228017002403e8019009e012401384a501120004202800b07a202ec1e2850500e2609c02c804b00660cec3af93f71232245448092691212140402981490ace12bc0f5820f2fca01b428d93570af61f2c06183d3130207b417f805e801701f40048019001a013a004c00f0012009403e4009801600e440083bf0092002446197cc8013000405a800f07ce0024038400f809e002c01c83bf001b40ac019400b800202d402483d507c60f840084009923a27940194005827a006a001c0270952056c001807d000a00940ab4005800601f42808005020a02249d581230cda151c23180030012002c0ac9827174a60ac04a84c9077e0f5410e8b9f160600fc48a8917054a18ec934888905f20b7c16e80b702a9002e00281050112118c9d585470012048c001807d162204ac2458095043a2e7c48b925f260214140c7400980724b841df83c530560562002c00300fa14142a0875f000601f40218223123224544808909000a14040a285430ace4bdc04a814f005a0562002c0430446248446289150112121c2a0875f000601f401c81ef025a18340e881a106c2011c09180050a020512002c90924d212bc0f5851f0af607b417e400389521fdc38f815b0016041429d8003086210fc21e800502ae1d7cc018009028a1bfc257819909c60ac447d869312c61cb2004c08900ae4d440af8503095a010c27188f70445001621e843102b614ec044802b0e3e001404a89e5033a087448c8915122e23e4484925f001a114c00482c7001e36040e483bf031e140c24c81450eb212bc36884e2801f114c342853b012e004c00787d30931004e4f2891724be2454484821d033a14ec24392f9039604cc0948503017a051441684af11aa1d9a007c21d077e070454086d13109001654d8008800712a4007801f0006003c254815b0016041429d871f300601840528043009a088c24881451232053c47c96892925000e0098453001e06ec254800b020a056c015817502e61fdc38f807f0de2055c3af9803002a1a4c348863b0c6e18d40028e3f1eca58ec9928002800b048455984d7250e28544698909000a245411140158ebe14ec8bd82b109ae25cc45c8a14802700ac23f400f8952056c005810500561fdc38f809513ca2454484800d08a611fa006c19d0a76346428e8145095a140ca498043018e5bdc0a7400b8952056c044802b08c611fc044846315da1a1438f8431087e10f40c284b7034606fc4cf80950a7212b40ab89e53006246447c84e28013000401f4007801209e405f844b08fe002c0048279001e1414281818b017e112c00380130909001e0318fe1000e5f0a005c00904f2003c03c80830a0a140c0c5844f0e02002c225935128f6003457d846304e6238426280270aca09040564009802a367400e844b0012009c227802b1ec6005c05a401d8012009c2b78001010900560048015000202d200ac027002a00ac01e4015889e4002004c44f0012009c22587e9002a005e01e90e8802b0b1c8748ff5206a093443588172afe021c7af40098fd2112c24282c7002a022c2278b13002e40041638b1300ea25ec50280092071005e3f48027007a113c1638712802b009c05f844b089e030c00080150d261dd2005c195001e009c225844f00150026004863e8017002c242800105261b2c0058015008201ec3498da7016a24dc1c088730b9625ec81a8001049e032a009c0290de1001e291955f13d6163caa640018056000401d80130de200dc6b080012c56274c00389710002014400980150076343c03b8065008a003c0b58a16800f3dbc00381fb058e35841048ae7060a00040288d8d002a00ec0108055002e285c01189d3013200bc68740178002014400980150076005c3788034802f000414c86cb159a005401d80511b1a254c009843b11a621cc00b801c8043028c5794017800201446c689532a6e0082003c00100a236347b782a5002a001c00782790046274c02e835d002e00c402a8d0f111e3ca46da809080bb25c400a80010026001c007805d00cb000401d8045006618ec6a9836906de344c6978961013d0176011800100a200d400a40238002008a010c0cb004d001e0008013000e00ec00e800100a200543688034800f00046b080070042343a01bc00100b900c60008d6100a20054017c5cb27a5001e50b800100a2363400980150076001c0b59497002e) (ReplayFast.packedGroup 2 0x6009c0448009001600140368007000201c4281800c800300cc002806d00161c7c0248227000202d4060805b016659b4027400d80a600cc02481bb13ca246448085670096118cc158cbb0aa20042003c033000a01b402c81470016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39996 : (runProg 6 (evenMask 217) (s39996,get4 s39996 0) p39996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h70 h82 h88 h90 h99 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 (R u48 Z3274 48) 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4144,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5112 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2687 100),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z181,Z3517,(R (R Z7399 u24 24) u88 88),Z181⟩,⟨Z978,(R (R (R Z4396 u26 26) u90 90) u106 106),Z978,Z978⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R Z5328 u26 26) u90 90),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6721 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3719,(R (R Z7545 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1167,Z4724,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5580 u26 26) u90 90),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3025 63),(R Z6855 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z601 108),Z3885,(R Z7797 u104 104),(R u108 Z601 108)⟩,⟨Z1430,Z4882,Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6028,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3182,(R Z7049 u82 82),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,(R Z7235 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4206,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1659,Z5171,Z1659,Z1659⟩,⟨(R u113 Z2731 113),(R Z6460 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3561,Z7465,(R u1 Z213 1)⟩,⟨(R Z1021 u88 88),Z4424,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2029 u99 99),Z5371,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2906 u104 104),(R Z6748 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z459,Z3764,(R Z7571 u104 104),Z459⟩,⟨Z1274,Z4763,Z1274,Z1274⟩,⟨(R Z2319 u47 47),Z5729,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3073,(R (R Z6894 u70 70) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z631 15),Z3992,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1466,Z4929,Z1466,Z1466⟩,⟨(R u49 Z2543 49),Z6132,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3213,(R (R Z7091 u24 24) u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R (R Z7277 u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4268,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R (R Z5208 u26 26) u90 90),Z1783,Z1783⟩,⟨(R Z2777 u38 38),Z6568,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3617,(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z272 u38 38)⟩,⟨Z1072,Z4496,Z1072,Z1072⟩,⟨Z2125,(R (R Z5509 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z6768,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3817,(R Z7670 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨Z1366,Z4788,Z1366,Z1366⟩,⟨Z2354,Z5835,Z2354,Z2354⟩,⟨(R u108 Z3107 108),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z688,Z4038,Z688,Z688⟩,⟨Z1502,(R (R Z4977 u26 26) u90 90),Z1502,Z1502⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩,⟨Z3229,Z7136,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7316 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z948,(R Z4344 u106 106),Z948,Z948⟩,⟨Z1897,Z5247,Z1897,Z1897⟩,⟨(R u102 Z2799 102),(R Z6638 u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3665,(R (R Z7523 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R Z1102 u24 24),Z4640,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2156,(R (R Z5540 u26 26) u90 90),Z2156,Z2156⟩,⟨(R Z2988 u26 26),(R (R Z6804 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z3861,(R Z7740 u99 99),(R u79 Z557 79)⟩,⟨Z1400,(R (R Z4825 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u48 Z2468 48),(R Z5926 u104 104),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u63 Z3128 63),(R Z6997 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,⟨Z1540,Z5062,Z1540,Z1540⟩,⟨Z2665,(R Z6322 u104 104),Z2665,Z2665⟩,⟨(R u127 Z3257 127),(R Z7177 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3295 127),(R Z7216 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4164 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z5133,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2691,(R (R Z6388 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z186 100),Z3528,(R (R Z7403 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z985,(R (R Z4404 u26 26) u90 90),Z985,Z985⟩,⟨Z1978,(R (R Z5335 u26 26) u90 90),Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R Z6728 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3733,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z424 1)⟩,⟨(R Z1176 u88 88),Z4735,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z5600,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R Z6865 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z605,(R (R Z3919 u26 26) u90 90),Z7840,Z605⟩,⟨Z1440,(R Z4887 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2531 113),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3194,(R Z7061 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z7245 u82 82),(R u65 Z31 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4232,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3579,(R (R Z7490 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1027,Z4448,Z1027,Z1027⟩,⟨(R u48 Z2050 48),Z5394,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6753 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z477,Z3771,Z7620,Z477⟩,⟨(R Z1283 u90 90),(R (R Z4770 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,(R Z5733 u106 106),Z2330,Z2330⟩,⟨Z3084,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3996 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,Z4939,Z1479,Z1479⟩,⟨(R u49 Z2547 49),(R Z6144 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3217,Z7097,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R Z7287 u82 82),(R u65 Z70 65)⟩,⟨Z877,(R Z4288 u106 106),Z877,Z877⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5224 u26 26) u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u102 Z2782 102),(R Z6580 u99 99),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3632,(R (R Z7510 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1081,Z4512,Z1081,Z1081⟩,⟨(R Z2133 u106 106),(R (R Z5519 u26 26) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z6780,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3829,Z7677,(R u15 Z519 15)⟩,⟨Z1375,Z4797,Z1375,Z1375⟩,⟨(R u48 Z2361 48),(R Z5842 u106 106),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u108 Z3111 108),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z693,Z4050,Z693,Z693⟩,⟨Z1509,Z4989,Z1509,Z1509⟩,⟨(R u49 Z2608 49),(R Z6220 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3238 63),Z7146,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z152,Z3488,Z7320,Z152⟩,⟨Z952,Z4368,Z952,Z952⟩,⟨(R u102 Z1905 102),Z5266,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6660,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3686,(R (R Z7528 u24 24) u88 88),Z353⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4652 u106 106),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2162 u44 44),(R (R Z5561 u26 26) u90 90),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,Z6821,Z2992,Z2992⟩⟩,⟨⟨Z576,Z3868,(R Z7750 u104 104),Z576⟩,⟨Z1404,Z4851,Z1404,Z1404⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z5964 u82 82),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3140 63),(R Z7013 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4112,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1547 u90 90),Z5076,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2671 u36 36),(R (R Z6354 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3261 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7224 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z755 79),Z4186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1644,Z5143,Z1644,Z1644⟩,⟨Z2700,(R (R Z6396 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z195 1),Z3539,(R (R Z7409 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z995 u24 24),(R (R Z4412 u26 26) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1989,Z5341,Z1989,Z1989⟩,⟨Z2862,(R (R Z6734 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z440 65),Z3747,(R (R Z7556 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1181,(R Z4744 u106 106),Z1181,Z1181⟩,⟨Z2303,(R Z5636 u106 106),Z2303,Z2303⟩,⟨(R u127 Z3051 127),Z6873,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z609 108),Z3970,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1444 u90 90),Z4902,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2535 113),(R Z6080 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3200,(R (R Z7082 u24 24) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R Z7253 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4244,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,(R (R Z5194 u26 26) u90 90),Z1712,Z1712⟩,⟨Z2750,Z6512,Z2750,Z2750⟩⟩,⟨⟨Z255,Z3591,(R (R Z7497 u24 24) u88 88),Z255⟩,⟨Z1048,Z4460,Z1048,Z1048⟩,⟨Z2086,Z5409,Z2086,Z2086⟩,⟨(R u49 Z2917 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3794,Z7637,(R Z484 u26 26)⟩,⟨Z1341,Z4776,Z1341,Z1341⟩,⟨Z2343,Z5746,Z2343,Z2343⟩,⟨(R Z3095 u44 44),(R (R Z6913 u70 70) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4006,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1483,(R (R Z4952 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u49 Z2551 49),Z6168,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3221,(R Z7111 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,(R (R Z7293 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z888 u26 26),Z4302,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R Z5230 u26 26) u90 90),(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨Z2790,(R Z6600 u99 99),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3639,(R (R Z7514 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1085,Z4542,Z1085,Z1085⟩,⟨Z2142,(R (R Z5529 u26 26) u90 90),Z2142,Z2142⟩,⟨Z2965,(R (R Z6795 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z539 79),Z3842,Z7687,(R u79 Z539 79)⟩,⟨Z1387,(R (R Z4814 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u102 Z2382 102),(R Z5851 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3115,(R (R (R Z6957 u24 24) u70 70) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z704,Z4060,Z704,Z704⟩,⟨Z1516,Z5011,Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6246,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3495,Z7350,(R Z164 u36 36)⟩,⟨Z965,(R (R Z4376 u26 26) u90 90),Z965,Z965⟩,⟨Z1923,Z5291,Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6696,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3697,(R (R (R Z7535 u24 24) u88 88) u99 99),(R Z379 u24 24)⟩,⟨Z1129,(R Z4670 u106 106),Z1129,Z1129⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z5567 u26 26) u90 90) u106 106),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6826,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z589 u44 44),Z3876,Z7756,(R Z589 u44 44)⟩,⟨Z1414,Z4856,Z1414,Z1414⟩,⟨(R u49 Z2510 49),Z5988,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3154 127),(R Z7023 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4126,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1551 u90 90),Z5087,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u100 Z2679 100),(R (R Z6362 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u63 Z3266 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R Z7230 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4196,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),(R Z5165 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2712 49),(R Z6424 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R Z7437 u104 104),(R u1 Z206 1)⟩,⟨Z1016,(R (R Z4416 u26 26) u90 90),Z1016,Z1016⟩,⟨(R (R Z2024 u99 99) u104 104),Z5355,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2883 u24 24),(R Z6741 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3760,(R (R Z7564 u24 24) u88 88),(R u65 Z449 65)⟩,⟨(R Z1257 u26 26),(R (R Z4754 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2314,Z5661,Z2314,Z2314⟩,⟨(R u127 Z3062 127),Z6882,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,Z3982,Z618,Z618⟩,⟨Z1452,Z4921,Z1452,Z1452⟩,⟨(R u113 Z2539 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3209,(R (R (R Z7086 u24 24) u88 88) u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R (R Z7263 u82 82) u99 99),(R u1 Z40 1)⟩,⟨Z811,(R (R Z4260 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1736 u36 36),Z5203,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2766,Z6548,Z2766,Z2766⟩⟩,⟨⟨Z268,Z3613,(R (R Z7501 u24 24) u88 88),Z268⟩,⟨Z1058,Z4484,Z1058,Z1058⟩,⟨Z2107,(R (R Z5428 u26 26) u90 90),Z2107,Z2107⟩,⟨(R u49 Z2929 49),(R Z6762 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z506 u90 90),Z3810,(R Z7645 u104 104),(R Z506 u90 90)⟩,⟨Z1356,Z4783,Z1356,Z1356⟩,⟨Z2348,(R Z5821 u106 106),Z2348,Z2348⟩,⟨(R u108 Z3100 108),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z669,(R Z4024 u106 106),Z669,Z669⟩,⟨Z1496,(R (R Z4971 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3225,(R Z7121 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R (R Z7310 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z924,(R (R Z4316 u26 26) u90 90),Z924,Z924⟩,⟨Z1887,Z5236,Z1887,Z1887⟩,⟨Z2794,Z6616,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z334 79),Z3645,(R (R Z7519 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1095,Z4630,Z1095,Z1095⟩,⟨Z2146,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2146,Z2146⟩,⟨Z2979,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z550 79),Z3849,Z7720,(R u79 Z550 79)⟩,⟨Z1392,(R (R Z4820 u26 26) u90 90),Z1392,Z1392⟩,⟨(R (R Z2397 u106 106) u112 112),Z5882,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3124,(R Z6981 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z713,Z4072,Z713,Z713⟩,⟨Z1530,(R Z5040 u106 106),Z1530,Z1530⟩,⟨(R Z2645 u99 99),(R (R Z6294 u24 24) u88 88),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨(R u127 Z3253 127),Z7171,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3505,(R Z7382 u104 104),(R u100 Z176 100)⟩,⟨Z970,(R (R Z4392 u26 26) u90 90),Z970,Z970⟩,⟨(R u102 Z1967 102),Z5310,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2834 127),(R (R Z6714 u70 70) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3710,(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R Z1151 u24 24),Z4692,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2218 108),(R (R Z5574 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6847,Z3018,Z3018⟩⟩,⟨⟨Z594,Z3881,Z7767,Z594⟩,⟨Z1426,Z4877,Z1426,Z1426⟩,⟨(R u49 Z2518 49),Z6008,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3165 127),(R Z7042 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4136 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5104 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2683 100),(R (R Z6370 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4146,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5113 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2688,(R (R Z6378 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u100 Z182 100),Z3521,(R (R Z7400 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z979,(R (R Z4398 u26 26) u90 90),Z979,Z979⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R Z5329 u26 26) u90 90),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2847 127),(R (R Z6722 u70 70) u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3721,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨Z1168,Z4726,Z1168,Z1168⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5584 u26 26) u90 90),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3030 63),Z6857,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z602,Z3886,(R Z7822 u104 104),Z602⟩,⟨Z1437,(R Z4883 u106 106),Z1437,Z1437⟩,⟨(R u113 Z2528 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3185,(R Z7052 u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7237 u82 82),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4208,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6464,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R Z7472 u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4438,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u48 Z2038 48),Z5372,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2907 u88 88),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z463,Z3765,Z7572,Z463⟩,⟨Z1277,Z4765,Z1277,Z1277⟩,⟨Z2326,Z5730,Z2326,Z2326⟩,⟨Z3075,(R Z6895 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z3993 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1470,(R Z4930 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z6136 u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3214,(R (R Z7092 u24 24) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R Z7279 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4270,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z5214,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6572 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3618,(R (R Z7506 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1074,Z4502,Z1074,Z1074⟩,⟨Z2128,(R (R Z5510 u26 26) u90 90),Z2128,Z2128⟩,⟨(R u113 Z2947 113),Z6776,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3820,(R Z7672 u104 104),(R (R Z511 u90 90) u106 106)⟩,⟨Z1369,(R Z4792 u106 106),Z1369,Z1369⟩,⟨Z2355,Z5836,Z2355,Z2355⟩,⟨Z3108,(R (R (R Z6949 u24 24) u70 70) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z689,Z4040,Z689,Z689⟩,⟨Z1503,(R (R Z4978 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2595 49),(R Z6204 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3232 63),(R Z7139 u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3464,(R (R Z7317 u24 24) u88 88),(R Z139 u99 99)⟩,⟨Z949,Z4348,Z949,Z949⟩,⟨(R u102 Z1899 102),Z5260,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2801,(R Z6640 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z344 79),Z3668,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z344 79)⟩,⟨Z1111,Z4644,Z1111,Z1111⟩,⟨(R Z2157 u44 44),(R (R Z5541 u26 26) u90 90),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2989 u26 26),(R (R Z6805 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z562,Z3863,(R Z7741 u104 104),Z562⟩,⟨Z1401,Z4827,Z1401,Z1401⟩,⟨(R u48 Z2469 48),(R Z5956 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u63 Z3136 63),(R Z6999 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4102,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1541,(R Z5066 u106 106),Z1541,Z1541⟩,⟨(R Z2668 u36 36),Z6344,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3258 127),(R Z7182 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3297 127),(R (R Z7218 u82 82) u99 99),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4170,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5135,Z1629,Z1629⟩,⟨(R u100 Z2692 100),(R (R Z6390 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3531,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u100 Z187 100)⟩,⟨Z986,(R (R Z4409 u26 26) u90 90),Z986,Z986⟩,⟨Z1980,(R (R Z5337 u26 26) u90 90),Z1980,Z1980⟩,⟨Z2855,(R Z6729 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),(R (R Z4737 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,(R Z5601 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R Z6866 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z606 108),Z3926,Z7841,(R u108 Z606 108)⟩,⟨(R Z1441 u90 90),(R Z4888 u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6064 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3195,Z7062,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z7247 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4234,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6488,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3581,(R (R Z7491 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1038,Z4450,Z1038,Z1038⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5398 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6754 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z480 u26 26),Z3773,Z7622,(R Z480 u26 26)⟩,⟨(R Z1285 u90 90),Z4771,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R Z5735 u106 106),Z2338,Z2338⟩,⟨Z3086,(R (R Z6905 u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4000,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,Z4941,Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z6148,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3218,Z7101,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3433,(R Z7289 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z885 u26 26),Z4292,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5227 u26 26) u90 90),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2783,(R Z6588 u99 99),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z308 15),Z3633,(R (R Z7511 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1082,Z4522,Z1082,Z1082⟩,⟨(R Z2134 u106 106),(R (R Z5520 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z6791,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3830,Z7682,(R u15 Z524 15)⟩,⟨Z1376,Z4798,Z1376,Z1376⟩,⟨(R u48 Z2364 48),(R Z5844 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3112,(R (R (R Z6953 u24 24) u70 70) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z694,Z4052,Z694,Z694⟩,⟨Z1510,Z5004,Z1510,Z1510⟩,⟨(R u49 Z2609 49),(R Z6228 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3241 63),Z7148,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z158,Z3489,Z7329,Z158⟩,⟨Z960,(R (R Z4370 u26 26) u90 90),Z960,Z960⟩,⟨(R u102 Z1906 102),Z5267,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6668,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3688,(R (R Z7529 u24 24) u88 88),Z366⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z4653 u106 106),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2189,(R (R Z5563 u26 26) u90 90),Z2189,Z2189⟩,⟨Z3002,(R Z6822 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z579,Z3873,(R Z7751 u104 104),Z579⟩,⟨Z1411,(R Z4852 u106 106),Z1411,Z1411⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5970,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3151 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4120,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1548 u90 90),Z5077,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2672 u36 36),(R (R Z6356 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3263 127),(R Z7190 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R Z7227 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4188,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1645,Z5145,Z1645,Z1645⟩,⟨(R u49 Z2701 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3540,(R (R Z7410 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1004,(R (R Z4413 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z2001 u47 47),(R Z5345 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2871,Z6738,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R (R Z7561 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1235,Z4749,Z1235,Z1235⟩,⟨Z2304,(R Z5637 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3056 127),Z6878,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z610 108),Z3976,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1445,(R (R Z4907 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u113 Z2536 113),(R Z6088 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3201,(R (R Z7083 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R Z7254 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4250,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5197,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2753,(R Z6536 u99 99),Z2753,Z2753⟩⟩,⟨⟨Z258,Z3593,(R (R Z7498 u24 24) u88 88),Z258⟩,⟨Z1051,Z4468,Z1051,Z1051⟩,⟨Z2089,Z5415,Z2089,Z2089⟩,⟨(R u49 Z2920 49),(R Z6758 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3795,Z7639,(R Z485 u26 26)⟩,⟨Z1343,(R Z4777 u106 106),Z1343,Z1343⟩,⟨Z2344,Z5751,Z2344,Z2344⟩,⟨(R Z3096 u44 44),(R (R (R Z6918 u24 24) u70 70) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4018,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1490,(R (R Z4966 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R Z6176 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3222,Z7112,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R (R Z7307 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z889 u26 26),Z4310,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1871,(R (R Z5232 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u102 Z2791 102),(R Z6602 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3641,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u15 Z320 15)⟩,⟨Z1086,Z4550,Z1086,Z1086⟩,⟨Z2143,(R (R Z5530 u26 26) u90 90),Z2143,Z2143⟩,⟨Z2971,(R (R Z6796 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z543 79),Z3843,(R Z7690 u104 104),(R u79 Z543 79)⟩,⟨Z1388,(R (R Z4815 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R Z5852 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u108 Z3116 108),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z707,Z4064,Z707,Z707⟩,⟨Z1520,Z5034,Z1520,Z1520⟩,⟨(R u113 Z2624 113),Z6256,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3250 127),Z7160,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3496,(R Z7355 u104 104),(R Z165 u36 36)⟩,⟨Z966,(R (R Z4378 u26 26) u90 90),Z966,Z966⟩,⟨(R u102 Z1955 102),(R Z5295 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2824 63),Z6700,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3701,(R (R (R Z7536 u24 24) u88 88) u99 99),(R (R Z400 u70 70) u88 88)⟩,⟨Z1142,(R Z4672 u106 106),Z1142,Z1142⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R (R Z5569 u26 26) u90 90) u106 106),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6836,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z590 u44 44),Z3878,Z7758,(R Z590 u44 44)⟩,⟨(R Z1415 u26 26),Z4857,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2511 49),Z5992,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3162 127),(R Z7026 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4128,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1552 u90 90),(R (R Z5088 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2680,(R (R Z6364 u24 24) u88 88),Z2680,Z2680⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7231 u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R Z4198 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1655,Z5166,Z1655,Z1655⟩,⟨(R u49 Z2717 49),Z6444,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3557,Z7442,(R u1 Z207 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4418 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5361,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R Z2884 u24 24),Z6742,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R (R Z7565 u24 24) u88 88),(R u65 Z450 65)⟩,⟨(R Z1259 u26 26),Z4757,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2316 u47 47),Z5662,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3063 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3984,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1454,(R (R Z4923 u26 26) u90 90),Z1454,Z1454⟩,⟨(R u113 Z2540 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3210,(R (R Z7087 u24 24) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,(R (R Z7264 u82 82) u99 99),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4262,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1737 u38 38),Z5205,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z6556,Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3614,(R (R Z7502 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1063,(R Z4486 u106 106),Z1063,Z1063⟩,⟨Z2108,(R (R Z5429 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z6763 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3811,Z7646,(R Z507 u106 106)⟩,⟨Z1361,(R (R Z4785 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u48 Z2349 48),(R Z5822 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3101,(R Z6940 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,⟨Z1497,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2573 113),(R Z6184 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3226,Z7131,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R (R (R Z7311 u24 24) u88 88) u99 99),(R u65 Z116 65)⟩,⟨Z937,Z4320,Z937,Z937⟩,⟨(R Z1893 u38 38),Z5239,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2795 102),Z6628,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3649,(R (R Z7520 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1096,Z4632,Z1096,Z1096⟩,⟨Z2153,(R (R Z5536 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2982,(R (R Z6800 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z551 79),Z3854,Z7728,(R u79 Z551 79)⟩,⟨Z1393,(R (R Z4821 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3125 63),(R (R Z6985 u70 70) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z716,Z4076,Z716,Z716⟩,⟨Z1534,(R Z5041 u106 106),Z1534,Z1534⟩,⟨Z2647,(R (R Z6296 u24 24) u88 88),Z2647,Z2647⟩,⟨(R u127 Z3254 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3506,Z7387,(R u100 Z177 100)⟩,⟨Z972,(R (R (R Z4393 u26 26) u90 90) u106 106),Z972,Z972⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5313 u26 26) u90 90),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3713,(R (R Z7542 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1153 u24 24),Z4700,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2219 108),(R (R Z5575 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),(R Z6848 u99 99),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z595 108),Z3882,Z7768,(R u108 Z595 108)⟩,⟨Z1427,Z4878,Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z6013,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3166 127),(R Z7043 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4138,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5107 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,(R (R Z6372 u24 24) u88 88),Z2684,Z2684⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4158,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,(R (R Z5114 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u100 Z2689 100),(R (R Z6380 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3524,(R (R Z7401 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z980,(R (R Z4400 u26 26) u90 90),Z980,Z980⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R Z5332 u26 26) u90 90),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6723 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3722,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1171,Z4728,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5585 u26 26) u90 90),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3031 63),Z6859,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z603,Z3907,(R Z7827 u104 104),Z603⟩,⟨Z1438,(R Z4884 u106 106),Z1438,Z1438⟩,⟨(R u113 Z2529 113),(R Z6042 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3188,(R (R Z7054 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z7241 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4224,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6468 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,Z7485,(R u65 Z233 65)⟩,⟨Z1023,Z4440,Z1023,Z1023⟩,⟨(R u48 Z2039 48),(R Z5390 u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6751 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z3767,Z7574,Z466⟩,⟨Z1280,Z4767,Z1280,Z1280⟩,⟨Z2327,Z5731,Z2327,Z2327⟩,⟨Z3080,(R Z6897 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3994 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z4935,Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6140,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3215,(R (R Z7093 u24 24) u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R Z7280 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4282,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5222 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),(R (R Z6574 u99 99) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z3619,(R (R Z7508 u24 24) u88 88),Z300⟩,⟨Z1075,Z4504,Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),Z6777,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z3823,Z7674,Z512⟩,⟨Z1370,Z4793,Z1370,Z1370⟩,⟨Z2358,Z5837,Z2358,Z2358⟩,⟨(R u108 Z3109 108),(R (R (R (R Z6950 u24 24) u70 70) u88 88) u99 99),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z690,Z4046,Z690,Z690⟩,⟨Z1504,Z4980,Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3233 63),(R Z7141 u99 99),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7318 u24 24) u88 88),Z141⟩,⟨Z950,Z4352,Z950,Z950⟩,⟨(R u102 Z1900 102),(R Z5261 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,(R Z6648 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3680,(R (R Z7525 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4646,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2158 u44 44),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2990 u26 26),(R Z6811 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z565,Z3864,Z7747,Z565⟩,⟨Z1402,(R Z4831 u106 106),Z1402,Z1402⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5960,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u63 Z3137 63),(R Z7000 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4104,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1542,Z5072,Z1542,Z1542⟩,⟨Z2669,Z6348,Z2669,Z2669⟩,⟨(R u127 Z3259 127),(R Z7185 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3299 127),(R Z7221 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z753 79),Z4172,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),Z5136,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2693 100),(R (R Z6392 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z188,Z3536,(R (R Z7407 u24 24) u88 88),Z188⟩,⟨Z990,(R (R Z4410 u26 26) u90 90),Z990,Z990⟩,⟨Z1983,(R (R Z5338 u26 26) u90 90),Z1983,Z1983⟩,⟨Z2859,(R Z6730 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R (R Z7553 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),Z4738,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2301,Z5606,Z2301,Z2301⟩,⟨(R u127 Z3049 127),Z6870,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3946 u106 106),Z7852,(R u108 Z607 108)⟩,⟨(R Z1442 u90 90),Z4897,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z6068 u70 70) u99 99),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3196,Z7067,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R (R Z7250 u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4236,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6496,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3582,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z244 u70 70)⟩,⟨Z1039,Z4452,Z1039,Z1039⟩,⟨Z2083,(R Z5400 u106 106),Z2083,Z2083⟩,⟨Z2912,(R (R Z6755 u82 82) u99 99),Z2912,Z2912⟩⟩,⟨⟨(R Z482 u26 26),Z3774,Z7627,(R Z482 u26 26)⟩,⟨(R Z1286 u90 90),Z4772,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R Z5736 u106 106),Z2339,Z2339⟩,⟨(R Z3092 u44 44),(R (R Z6907 u70 70) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4002,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,(R Z4945 u106 106),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z6156,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3219,Z7106,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R Z7290 u82 82),(R u1 Z89 1)⟩,⟨(R Z886 u26 26),Z4294,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1860 100),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2787 102),(R Z6596 u99 99),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,(R (R Z7512 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1083,Z4524,Z1083,Z1083⟩,⟨Z2135,(R (R Z5521 u26 26) u90 90),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3831,Z7684,(R u15 Z530 15)⟩,⟨Z1381,(R (R Z4799 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2367,(R Z5845 u106 106),Z2367,Z2367⟩,⟨(R u108 Z3113 108),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z695,Z4056,Z695,Z695⟩,⟨Z1514,Z5009,Z1514,Z1514⟩,⟨(R u49 Z2610 49),(R Z6232 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7152 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z7333,Z162⟩,⟨Z961,(R (R Z4372 u26 26) u90 90),Z961,Z961⟩,⟨(R u102 Z1907 102),(R Z5285 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2815 63),Z6669,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3690,(R (R Z7530 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z4656 u106 106),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2203,(R (R Z5564 u26 26) u90 90),Z2203,Z2203⟩,⟨(R Z3012 u106 106),Z6823,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z587 u44 44),Z3874,(R Z7753 u104 104),(R Z587 u44 44)⟩,⟨Z1412,Z4853,Z1412,Z1412⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z5974 u24 24) u88 88),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u127 Z3152 127),(R (R Z7019 u70 70) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4122,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),Z5083,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2673 u36 36),(R (R Z6358 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3264,(R (R Z7195 u82 82) u104 104),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7228 u82 82),(R u65 Z21 65)⟩,⟨Z758,Z4190,Z758,Z758⟩,⟨Z1651,Z5146,Z1651,Z1651⟩,⟨(R u49 Z2706 49),Z6404,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z7424,(R u1 Z200 1)⟩,⟨Z1005,(R (R Z4414 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z2002 u47 47),Z5346,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2880,(R Z6739 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R (R Z7562 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1248,Z4750,Z1248,Z1248⟩,⟨Z2312,Z5640,Z2312,Z2312⟩,⟨(R u127 Z3057 127),Z6880,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z611 108),Z3978,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1446 u90 90),Z4910,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2537 113),(R Z6096 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3203,(R (R Z7084 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R Z7255 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),Z4252,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5200,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2755,Z6540,Z2755,Z2755⟩⟩,⟨⟨Z261,Z3595,(R (R Z7499 u24 24) u88 88),Z261⟩,⟨Z1052,Z4470,Z1052,Z1052⟩,⟨Z2095,(R (R Z5420 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R Z6760 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z3799,(R Z7643 u99 99),Z486⟩,⟨Z1350,Z4781,Z1350,Z1350⟩,⟨Z2345,(R Z5818 u106 106),Z2345,Z2345⟩,⟨(R Z3097 u44 44),(R Z6920 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4020,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R (R Z4967 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3223,Z7114,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,(R (R Z7308 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z917,Z4312,Z917,Z917⟩,⟨Z1885,(R (R Z5233 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2792,(R Z6604 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z3642,(R (R Z7516 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1093,(R Z4624 u106 106),Z1093,Z1093⟩,⟨Z2144,(R (R Z5531 u26 26) u90 90),Z2144,Z2144⟩,⟨Z2976,(R (R (R Z6797 u24 24) u88 88) u99 99),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z544 79),Z3847,(R Z7704 u99 99),(R u79 Z544 79)⟩,⟨Z1389,(R (R Z4818 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2384,Z5867,Z2384,Z2384⟩,⟨(R u108 Z3117 108),(R Z6972 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z709,(R (R Z4066 u26 26) u90 90),Z709,Z709⟩,⟨Z1528,Z5035,Z1528,Z1528⟩,⟨(R u113 Z2633 113),Z6288,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3251 127),Z7162,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3498,Z7356,(R u100 Z174 100)⟩,⟨Z967,(R (R Z4380 u26 26) u90 90),Z967,Z967⟩,⟨(R u102 Z1956 102),(R Z5296 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6712,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3703,(R (R (R Z7537 u24 24) u88 88) u99 99),(R (R Z401 u70 70) u104 104)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R Z5570 u26 26) u90 90) u106 106),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6842,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R Z591 u44 44),Z3879,Z7765,(R Z591 u44 44)⟩,⟨(R Z1420 u26 26),Z4858,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2514 49),Z6000,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3163 127),(R Z7033 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4132,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5102 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u63 Z3268 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z7232 u82 82),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z4200 u26 26) u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1656 u88 88),Z5167,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,Z7451,(R u1 Z211 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4420 u26 26) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2027 u104 104),Z5365,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,Z6744,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R (R Z7566 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R Z1260 u26 26),Z4760,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2317 u47 47),Z5706,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3068,(R (R (R Z6887 u24 24) u70 70) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),Z3986,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,Z4924,Z1464,Z1464⟩,⟨Z2541,Z6120,Z2541,Z2541⟩,⟨Z3211,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R (R Z7274 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4264,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5206,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2774 u38 38),Z6564,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3615,(R (R (R Z7503 u24 24) u88 88) u99 99),(R Z270 u38 38)⟩,⟨Z1070,(R Z4488 u106 106),Z1070,Z1070⟩,⟨Z2121,(R (R Z5430 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3813,Z7648,(R (R Z508 u90 90) u106 106)⟩,⟨Z1363,Z4786,Z1363,Z1363⟩,⟨(R u48 Z2351 48),Z5825,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u108 Z3105 108),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z676,Z4030,Z676,Z676⟩,⟨Z1499,(R (R Z4974 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2575 113),(R Z6188 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3227,Z7133,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R (R Z7312 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z940,Z4324,Z940,Z940⟩,⟨(R Z1894 u38 38),Z5244,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6630 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3661,(R (R Z7521 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1098 u24 24),Z4637,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2154,(R (R Z5537 u26 26) u90 90),Z2154,Z2154⟩,⟨Z2986,(R (R Z6802 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),Z3858,(R Z7737 u99 99),(R u79 Z555 79)⟩,⟨Z1394,(R (R Z4823 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5898 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3126 63),(R Z6988 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4092,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1535,Z5055,Z1535,Z1535⟩,⟨Z2652,Z6312,Z2652,Z2652⟩,⟨(R u127 Z3255 127),(R Z7175 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z178,Z3508,Z7395,Z178⟩,⟨Z973,(R (R (R Z4394 u26 26) u90 90) u106 106),Z973,Z973⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z5320 u106 106),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6718 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3716,(R (R Z7543 u24 24) u88 88),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R Z1154 u24 24),Z4706,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z5578 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3023 63),(R Z6852 u99 99),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z599,Z3883,(R (R Z7778 u99 99) u104 104),Z599⟩,⟨Z1428,Z4880,Z1428,Z1428⟩,⟨(R u113 Z2525 113),Z6016,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3175,(R (R Z7046 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),Z4140,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2685 100),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3294 127),(R Z7215 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4160,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),Z5127,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2690 100),(R (R Z6386 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3525,(R (R (R Z7402 u24 24) u88 88) u99 99),(R u100 Z185 100)⟩,⟨Z984,(R (R Z4402 u26 26) u90 90),Z984,Z984⟩,⟨Z1977,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z6724 u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3724,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1174,Z4733,Z1174,Z1174⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z5586 u26 26) u90 90),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3036 63),Z6860,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z3918 u26 26) u90 90),Z7839,(R u108 Z604 108)⟩,⟨Z1439,(R Z4886 u106 106),Z1439,Z1439⟩,⟨(R u113 Z2530 113),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3189,Z7058,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z7244 u82 82),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4228 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6472,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3578,(R (R Z7489 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1025,(R Z4444 u106 106),Z1025,Z1025⟩,⟨Z2040,Z5392,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6752 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z3769,Z7575,Z472⟩,⟨(R Z1282 u90 90),Z4768,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,(R Z5732 u106 106),Z2328,Z2328⟩,⟨Z3082,(R Z6900 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3995 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R (R Z4938 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z6142 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3216,(R (R Z7094 u24 24) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R Z7282 u82 82),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4284,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5223 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R (R Z6576 u99 99) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3620,(R (R Z7509 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1076,Z4510,Z1076,Z1076⟩,⟨(R Z2131 u106 106),(R (R Z5518 u26 26) u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3826,Z7676,(R u15 Z518 15)⟩,⟨Z1371,Z4796,Z1371,Z1371⟩,⟨(R u48 Z2360 48),(R Z5838 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3110,(R (R (R Z6951 u24 24) u70 70) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z691,Z4048,Z691,Z691⟩,⟨Z1508,Z4983,Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3237 63),(R Z7144 u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z146,Z3467,(R (R Z7319 u24 24) u88 88),Z146⟩,⟨Z951,Z4360,Z951,Z951⟩,⟨(R u102 Z1901 102),Z5265,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),(R Z6652 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z3684,(R (R Z7527 u24 24) u88 88),Z349⟩,⟨(R (R Z1124 u82 82) u88 88),Z4648,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),(R (R Z5560 u26 26) u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2991 u26 26),(R Z6820 u99 99),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z567,Z3866,(R Z7748 u104 104),Z567⟩,⟨Z1403,Z4836,Z1403,Z1403⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z5962 u82 82),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3138 63),(R (R Z7006 u70 70) u99 99),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4110,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1546,(R (R Z5074 u26 26) u90 90),Z1546,Z1546⟩,⟨(R Z2670 u36 36),(R (R Z6350 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3260 127),(R Z7186 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3316 u112 112),(R Z7223 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4180,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),Z5137,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2695,(R (R Z6394 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z194,Z3538,(R (R Z7408 u24 24) u88 88),Z194⟩,⟨(R Z991 u24 24),(R (R Z4411 u26 26) u90 90),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1984,(R (R Z5339 u26 26) u90 90),Z1984,Z1984⟩,⟨Z2860,(R Z6731 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3741,(R (R Z7554 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),Z4740,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2302,Z5630,Z2302,Z2302⟩,⟨(R u127 Z3050 127),Z6871,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z608,Z3950,Z608,Z608⟩,⟨(R Z1443 u90 90),Z4901,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3198,(R (R Z7068 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z7251 u82 82),Z35⟩,⟨(R u79 Z787 79),Z4242,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5193,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6508 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z3589,(R (R Z7495 u24 24) u88 88),Z249⟩,⟨Z1046,Z4458,Z1046,Z1046⟩,⟨Z2084,Z5405,Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R Z6756 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3793,Z7633,(R Z483 u26 26)⟩,⟨Z1287,Z4773,Z1287,Z1287⟩,⟨Z2342,(R Z5737 u106 106),Z2342,Z2342⟩,⟨(R Z3094 u44 44),(R (R (R Z6910 u70 70) u82 82) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4004,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,Z4950,Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z6164,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3220,Z7108,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R Z7291 u82 82),(R u1 Z91 1)⟩,⟨Z887,Z4296,Z887,Z887⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5229 u26 26) u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u102 Z2789 102),(R Z6597 u99 99),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3637,(R (R (R Z7513 u24 24) u88 88) u99 99),(R u15 Z315 15)⟩,⟨Z1084,Z4534,Z1084,Z1084⟩,⟨Z2141,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2141,Z2141⟩,⟨Z2961,(R (R Z6794 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z3832,Z7686,(R u15 Z531 15)⟩,⟨Z1382,(R (R Z4813 u26 26) u90 90),Z1382,Z1382⟩,⟨(R Z2373 u38 38),(R Z5846 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u108 Z3114 108),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z703,Z4058,Z703,Z703⟩,⟨Z1515,Z5010,Z1515,Z1515⟩,⟨(R u113 Z2621 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3248 127),(R Z7154 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3493,Z7340,(R Z163 u36 36)⟩,⟨Z964,(R (R Z4374 u26 26) u90 90),Z964,Z964⟩,⟨Z1912,Z5289,Z1912,Z1912⟩,⟨(R u63 Z2820 63),Z6672,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3691,(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R Z378 u24 24)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z4664 u106 106),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2204,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2204,Z2204⟩,⟨(R Z3013 u90 90),Z6825,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),Z3875,Z7755,(R Z588 u44 44)⟩,⟨Z1413,Z4854,Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3153 127),(R (R Z7020 u70 70) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4124,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1550,Z5086,Z1550,Z1550⟩,⟨Z2678,(R (R Z6360 u24 24) u88 88),Z2678,Z2678⟩,⟨(R u63 Z3265 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R (R Z7229 u82 82) u99 99),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4192,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1653 u88 88),Z5147,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3543,Z7433,(R u1 Z201 1)⟩,⟨Z1006,(R (R Z4415 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2019,Z5352,Z2019,Z2019⟩,⟨(R Z2881 u24 24),Z6740,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R (R Z7563 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1254,Z4751,Z1254,Z1254⟩,⟨Z2313,Z5660,Z2313,Z2313⟩,⟨(R u127 Z3061 127),Z6881,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z612,Z3980,Z612,Z612⟩,⟨Z1447,Z4918,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6100 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3208,(R (R Z7085 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R Z7256 u82 82),(R u1 Z39 1)⟩,⟨(R Z810 u112 112),(R (R Z4258 u26 26) u90 90),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5201 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,(R Z6544 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z264,Z3596,(R (R Z7500 u24 24) u88 88),Z264⟩,⟨Z1057,Z4482,Z1057,Z1057⟩,⟨Z2099,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R Z6761 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z496,Z3800,Z7644,Z496⟩,⟨Z1355,Z4782,Z1355,Z1355⟩,⟨Z2347,(R Z5820 u106 106),Z2347,Z2347⟩,⟨Z3099,(R Z6929 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),(R Z4022 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z4968 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3224,Z7117,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R (R Z7309 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z922,(R (R Z4314 u26 26) u90 90),Z922,Z922⟩,⟨Z1886,(R (R Z5234 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u102 Z2793 102),Z6608,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3644,(R (R Z7518 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1094,Z4628,Z1094,Z1094⟩,⟨Z2145,(R (R Z5534 u26 26) u90 90),Z2145,Z2145⟩,⟨Z2977,(R (R Z6798 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z545 79),Z3848,(R Z7714 u104 104),(R u79 Z545 79)⟩,⟨Z1390,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1390,Z1390⟩,⟨(R u102 Z2394 102),Z5872,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3119,(R Z6979 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z710,(R (R Z4068 u26 26) u90 90),Z710,Z710⟩,⟨Z1529,(R Z5037 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3252 127),Z7169,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z175,Z3501,Z7361,Z175⟩,⟨Z969,(R (R Z4390 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1958 102),(R Z5297 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2829,(R Z6713 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3708,(R (R (R Z7538 u24 24) u88 88) u99 99),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R Z1150 u24 24),Z4684,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6844,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z593,Z3880,Z7766,Z593⟩,⟨Z1425,(R Z4876 u106 106),Z1425,Z1425⟩,⟨(R u49 Z2515 49),(R Z6004 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3164 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4134 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5103 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,(R (R (R Z6368 u24 24) u88 88) u99 99),Z2682,Z2682⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7206 u24 24) u82 82) u88 88) u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7234 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4204,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),Z5169,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),Z6456,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3560,(R Z7458 u99 99),(R u1 Z212 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4422,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5366 u106 106),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2896,Z6747,Z2896,Z2896⟩⟩,⟨⟨Z455,Z3763,Z7568,Z455⟩,⟨Z1273,(R Z4761 u106 106),Z1273,Z1273⟩,⟨(R Z2318 u47 47),(R Z5725 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3071,(R Z6891 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),Z3988,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,Z4926,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6124,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3212,(R (R Z7089 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R (R Z7276 u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4266,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5207,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2776 u38 38),Z6565,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3616,(R (R Z7504 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1071,Z4492,Z1071,Z1071⟩,⟨Z2122,(R Z5493 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6767,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3816,Z7651,(R (R Z509 u90 90) u106 106)⟩,⟨Z1364,Z4787,Z1364,Z1364⟩,⟨(R u48 Z2352 48),Z5831,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3106,(R (R (R Z6947 u24 24) u70 70) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z682,Z4032,Z682,Z682⟩,⟨Z1500,(R (R Z4976 u26 26) u90 90),Z1500,Z1500⟩,⟨(R Z2593 u82 82),(R Z6192 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3228,Z7134,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z941,Z4340,Z941,Z941⟩,⟨(R Z1896 u38 38),Z5245,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2798 102),(R Z6632 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3663,(R (R (R Z7522 u24 24) u88 88) u99 99),(R u79 Z341 79)⟩,⟨(R Z1100 u24 24),Z4638,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2155,(R (R Z5539 u26 26) u90 90),Z2155,Z2155⟩,⟨(R Z2987 u26 26),(R (R Z6803 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3860,(R Z7739 u99 99),(R u79 Z556 79)⟩,⟨Z1399,(R (R Z4824 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5922,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3127 63),(R (R Z6992 u70 70) u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4098,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1536,(R (R Z5059 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2658,(R Z6314 u99 99),Z2658,Z2658⟩,⟨(R u127 Z3256 127),(R Z7176 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3510,(R (R Z7398 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z974,(R (R (R Z4395 u26 26) u90 90) u106 106),Z974,Z974⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z5327 u26 26) u90 90),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6719 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3718,(R (R Z7544 u24 24) u88 88),Z406⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨(R Z2241 u99 99),(R (R Z5579 u26 26) u90 90),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3024 63),(R Z6853 u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z600 108),Z3884,(R Z7786 u99 99),(R u108 Z600 108)⟩,⟨Z1429,Z4881,Z1429,Z1429⟩,⟨(R u113 Z2526 113),Z6024,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3177,(R Z7047 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),Z4142,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5110 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2686,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2686,Z2686⟩,⟨(R u63 Z3273 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39996 ok39996)
