import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262583201856) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 101164465455116) (lf 1433647) (lf 1433647)) (node (lf 6510321755) (lf 8117513256112264724548) (lf 6510321755) (lf 6510321755)) (lf 8657969217)) (node (node (lf 7453250302387237781643) (lf 8043645207327418089526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 81369229738004) (lf 135802102669463) (lf 135802102669463)) (lf 16443613413) (lf 3473729)) (node (node (lf 99516339626117) (lf 945830694914506760) (lf 99516339626117) (lf 99516339626117)) (node (lf 1153027620231119008) (lf 129755526299716) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040943823) (lf 3424633)) (node (node (lf 990878240020267148) (lf 1044950569250971730) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 62127843385361) (lf 8707746009480191049784) (lf 62127843385361) (lf 62127843385361)) (lf 8255135803) (lf 131951865233436))) (node (node (node (lf 4630618117) (lf 1966192) (lf 4630618117) (lf 4630618117)) (node (lf 1581201) (lf 972878683977482252) (lf 1581201) (lf 1581201)) (node (lf 123160135155868) (lf 127557845188678) (lf 123160135155868) (lf 123160135155868)) (lf 3318163)) (node (node (lf 1171471) (lf 9298167921729048674362) (lf 1171471) (lf 1171471)) (node (lf 106115288719541) (lf 9003056024455457079316) (lf 106115288719541) (lf 106115288719541)) (lf 7584161865) (lf 3162443)) (node (node (lf 14429642887) (lf 990873288258060308) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 16375513168) (lf 40136939708425) (lf 40136939708425)) (lf 17248952553) (lf 85771570872336)) (node (node (lf 1269911) (lf 9002677715489687502856) (lf 1269911) (lf 1269911)) (node (lf 6241804357) (lf 1098979471933440056) (lf 6241804357) (lf 6241804357)) (lf 68727329235005) (lf 7379562406379015110684))) (node (node (node (lf 11208351879) (lf 113261375242286) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376486105234) (lf 111060607123476) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12986944728738600452128) (lf 1099005860212703312) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375385)) (node (node (lf 44531361882121) (lf 119860189937736) (lf 44531361882121) (lf 44531361882121)) (node (lf 855786745484361882) (lf 11945869362) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040960235) (lf 3490135)) (node (node (lf 10537361555) (lf 778320) (lf 10537361555) (lf 10537361555)) (node (lf 1044953874296242312) (lf 9002956955159259398182) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 958579) (lf 138548129792016)) (node (node (lf 6509830161) (lf 74771488800776) (lf 6509830161) (lf 6509830161)) (node (lf 119311441748119) (lf 107756837699644) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606910172) (lf 8043744272225569259548))) (node (node (node (lf 1138699) (lf 8855337974269622157364) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 7748461254658811691028) (lf 134702322573461) (lf 134702322573461)) (lf 1925349) (lf 3162411)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 13153894460) (lf 532543) (lf 532543)) (lf 1639378441600868452) (lf 3178857)) (node (node (lf 51131384569869) (lf 105015709139000) (lf 51131384569869) (lf 51131384569869)) (node (lf 100949364644900102929465358) (lf 945853783786258482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986667575) (lf 113259361976336)) (node (node (lf 126455515504774) (lf 118756383260680) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510733439179) (lf 1044950569250865212) (lf 121510733439179) (lf 121510733439179)) (lf 2056431) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 111060070252556) (lf 11745452199) (lf 11745452199)) (node (lf 6241869853) (lf 1062968272469459012) (lf 6241869853) (lf 6241869853)) (lf 17249050817)) (node (node (lf 1206973497100812292) (lf 123157516910646) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653869361651925158) (lf 1044916484390387732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274567) (lf 3178821)) (node (node (lf 98966046916740) (lf 9396019212) (lf 98966046916740) (lf 98966046916740)) (node (lf 15302459589) (lf 1769542) (lf 15302459589) (lf 15302459589)) (lf 16040714415) (lf 3187075)) (node (node (lf 270351) (lf 129756868477023) (lf 270351) (lf 270351)) (node (lf 12396716465226540187664) (lf 990893079265853496) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16980598971) (lf 7379508363183486566428))) (node (node (node (lf 13221568645) (lf 123159127523406) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 7748515293456293724172) (lf 1466419) (lf 1466419)) (node (lf 138553499295900) (lf 8707809069770579001418) (lf 138553499295900) (lf 138553499295900)) (lf 3227913)) (node (node (lf 9731956875) (lf 113262583201856) (lf 9731956875) (lf 9731956875)) (node (lf 12416630964) (lf 111061815083046) (lf 12416630964) (lf 12416630964)) (lf 1080992019110461640) (lf 3457359)) (node (node (lf 10330428900450144256008) (lf 12819185706) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 57729796874309) (lf 14765719644) (lf 57729796874309) (lf 57729796874309)) (lf 7718199347) (lf 7379400270195359711248)) (node (node (lf 1237135) (lf 107761266884616) (lf 1237135) (lf 1237135)) (node (lf 5570600981) (lf 8707809059874974351416) (lf 5570600981) (lf 5570600981)) (lf 114852675792889672658288700) (lf 109961632350236))) (node (node (node (lf 1140924423) (lf 100067638165556) (lf 1140924423) (lf 1140924423)) (node (lf 31339638579221) (lf 120956211920916) (lf 31339638579221) (lf 31339638579221)) (node (lf 141302345474265) (lf 1062968273408983122) (lf 141302345474265) (lf 141302345474265)) (lf 3522841)) (node (node (lf 10035389081661512728584) (lf 117661569302606) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9224227823600260169882) (lf 134152364916786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943819) (lf 3277149)) (node (node (lf 12550627475) (lf 1827032) (lf 12550627475) (lf 12550627475)) (node (lf 1486237360290619402) (lf 8560118005998136262698) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139104664576181) (lf 98965710602256)) (node (node (lf 15100813469) (lf 882780299124572168) (lf 15100813469) (lf 15100813469)) (node (lf 1108007568621101206) (lf 1044942872669356092) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1056887) (lf 105564793733166))) (node (node (node (lf 5033271307) (lf 119858847760436) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 8707691946493453205524) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1990891) (lf 3162419)) (node (node (lf 12013723795) (lf 9298140911126400680014) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 1769532) (lf 1581247) (lf 1581247)) (lf 16175177957) (lf 3178861)) (node (node (lf 85837127663781805736230924) (lf 107758515421244) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 122059683872910) (lf 945857082320977976) (lf 122059683872910) (lf 122059683872910)) (lf 16577781943) (lf 131951059927056)) (node (node (lf 1342130966965346314) (lf 8707809033486695284744) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510733373595) (lf 134154915053628) (lf 121510733373595) (lf 121510733373595)) (lf 1958111) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 127552744914956) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 9003056050843736145988) (lf 68725987057693) (lf 68725987057693)) (lf 1157563658807279808)) (node (node (lf 86321394720907) (lf 8265006138411358617658) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515577) (lf 8560235087493820203028) (lf 1515577) (lf 1515577)) (lf 16577798375) (lf 3293509)) (node (node (lf 188435) (lf 990868890211549196) (lf 188435) (lf 188435)) (node (lf 15302434948) (lf 14497169482) (lf 15302434948) (lf 15302434948)) (lf 62129722695761) (lf 3441021)) (node (node (lf 778267) (lf 9002641686692668473352) (lf 778267) (lf 778267)) (node (lf 6107586579) (lf 972888582535069752) (lf 6107586579) (lf 6107586579)) (lf 16846250171) (lf 9297969746852769595420))) (node (node (node (lf 882786900221427845) (lf 123159932829786) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 100617462112403) (lf 990868890010124300) (lf 100617462112403) (lf 100617462112403)) (node (lf 778327) (lf 1098993765584617552) (lf 778327) (lf 778327)) (lf 3195149)) (node (node (lf 13892706443) (lf 131954281152576) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 11408998442) (lf 33539064487979) (lf 33539064487979)) (lf 131957033582792) (lf 3244369)) (node (node (lf 1261038684136964104) (lf 13154902084) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 12101532530700077006856) (lf 134155183489116) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16443662515) (lf 102264245534736)) (node (node (lf 270365) (lf 14496628744) (lf 270365) (lf 270365)) (node (lf 7852498965) (lf 1062968271664152632) (lf 7852498965) (lf 7852498965)) (lf 139105067180253) (lf 113260167282716))) (node (node (node (lf 110510650499207) (lf 8264979113515059462196) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412501) (lf 7231871355800711905300) (lf 64324987412501) (lf 64324987412501)) (node (lf 1013431976714764448) (lf 9003056058540317540434) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490077)) (node (node (lf 9731940489) (lf 138552290541646) (lf 9731940489) (lf 9731940489)) (node (lf 33539064504349) (lf 111063023042616) (lf 33539064504349) (lf 33539064504349)) (lf 15772246187) (lf 3440993)) (node (node (lf 14698373275) (lf 15570108511) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 8560235099588448108586) (lf 120410416439435) (lf 120410416439435)) (lf 138554908754100) (lf 102264245534736)) (node (node (lf 1008911880453062800) (lf 9002893888271801679880) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 123159866687688) (lf 118760812396604) (lf 123159866687688) (lf 123159866687688)) (lf 974943) (lf 100067638165556))) (node (node (node (lf 10403029131) (lf 8265123228703135580212) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 118757188403220) (lf 31339772796967) (lf 31339772796967)) (lf 7852597349) (lf 3424567)) (node (node (lf 14161436819) (lf 107764958093380) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 16375513148) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 3342701)) (node (node (lf 88521223348365) (lf 1044942872669577284) (lf 88521223348365) (lf 88521223348365)) (node (lf 53331750412361) (lf 1062950674377441336) (lf 53331750412361) (lf 53331750412361)) (lf 1693423836555280488) (lf 100066027552796)) (node (node (lf 12550758539) (lf 9003056017858387312648) (lf 12550758539) (lf 12550758539)) (node (lf 138003407855771) (lf 1098986069003124804) (lf 138003407855771) (lf 138003407855771)) (lf 1056893) (lf 109963645616186)))) (node (node (node (node (lf 872488965) (lf 1687630) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 7748380185467472363532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977949) (lf 127550328799302) (lf 123709890977949) (lf 123709890977949)) (lf 3219847)) (node (node (lf 9731940485) (lf 119859250413626) (lf 9731940485) (lf 9731940485)) (node (lf 4362543157) (lf 1062968269248233492) (lf 4362543157) (lf 4362543157)) (lf 1108016365787996326) (lf 3227975)) (node (node (lf 5838921751) (lf 9932890132) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504451858438) (lf 1769552) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16175194349) (lf 3383707)) (node (node (lf 1319067) (lf 666607517010395144) (lf 1319067) (lf 1319067)) (node (lf 119861130453138) (lf 118759604486200) (lf 119861130453138) (lf 119861130453138)) (lf 68727732019261) (lf 7379535384781250838556))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (node (lf 133603213598867) (lf 101165002326036) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 1044956066809086032) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 7600842263877932630150) (lf 8855446067257749012544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816351084699) (lf 115460130095146) (lf 102816351084699) (lf 102816351084699)) (lf 8255283307) (lf 3539285)) (node (node (lf 6107144219) (lf 13557555274) (lf 6107144219) (lf 6107144219)) (node (lf 128107668906121) (lf 8117396146029278461990) (lf 128107668906121) (lf 128107668906121)) (lf 16846315699) (lf 117657408552976)) (node (node (lf 270353) (lf 828737103596027912) (lf 270353) (lf 270353)) (node (lf 1531287651154952212) (lf 9003002001051137835064) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 139104664527069) (lf 131951865233436))) (node (node (node (lf 900799099506311300) (lf 8265006135112823734324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299797) (lf 801722101559345172) (lf 64325524299797) (lf 64325524299797)) (node (lf 876645) (lf 9003056064037875679324) (lf 876645) (lf 876645)) (lf 3522847)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 120958627840056) (lf 68723839311925) (lf 68723839311925)) (lf 13429788193594314408036) (lf 3539297)) (node (node (lf 33537051025421) (lf 16375513183) (lf 33537051025421) (lf 33537051025421)) (node (lf 128657491845258) (lf 972878686527619122) (lf 128657491845258) (lf 128657491845258)) (lf 2023543) (lf 9298023783451228373008)) (node (node (lf 127005875364007) (lf 1044909887320539144) (lf 127005875364007) (lf 127005875364007)) (node (lf 15034163400) (lf 127550328799292) (lf 15034163400) (lf 15034163400)) (lf 2105583) (lf 113261777895476))) (node (node (node (lf 13624270987) (lf 7084387493895012302902) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 972885281584218132) (lf 101717107957911) (lf 101717107957911)) (lf 7852564549) (lf 3350935)) (node (node (lf 237589) (lf 12818907144) (lf 237589) (lf 237589)) (node (lf 11806492703664705601568) (lf 115461874925636) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175194347) (lf 3506545)) (node (node (lf 720662262378037388) (lf 127550328922182) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 53331750412305) (lf 7748515317645549535288) (lf 53331750412305) (lf 53331750412305)) (lf 1693423836420964408) (lf 1277980)) (node (node (lf 1400973) (lf 666609716033650700) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029675162) (lf 1044942872669454404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881) (lf 123157785346106))))) (node (node (node (node (node (lf 90117) (lf 117660629778496) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 9395732492) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057755) (lf 9002956971651933814852) (lf 68725987057755) (lf 68725987057755)) (lf 8657838145)) (node (node (lf 1155085) (lf 9298023804341949300790) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 945837291111841812) (lf 100617327796375) (lf 100617327796375)) (lf 15906676933) (lf 3506497)) (node (node (lf 810733704834072708) (lf 990866691188293640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 134153572876356) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 3449251)) (node (node (lf 990879889489035404) (lf 1062964968028889170) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 62128917192721) (lf 9002893914660080746552) (lf 62128917192721) (lf 62128917192721)) (lf 16980599027) (lf 138548935098396))) (node (node (node (lf 4630683653) (lf 2064508) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 8560117989505461846028) (lf 1974465) (lf 1974465)) (node (lf 1135030266232520860) (lf 1099005860212703302) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 3154255887) (lf 109964048269376) (lf 3154255887) (lf 3154255887)) (node (lf 105565532897460) (lf 101166210285606) (lf 105565532897460) (lf 105565532897460)) (lf 13282160193960349040712) (lf 3195211)) (node (node (lf 14429905047) (lf 1044916484390510612) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 14497235026) (lf 57729796874311) (lf 57729796874311)) (lf 1153054011731837160) (lf 6641530507245635469328)) (node (node (lf 1269903) (lf 97865662087176) (lf 1269903) (lf 1269903)) (node (lf 7852499027) (lf 972892980581646392) (lf 7852499027) (lf 7852499027)) (lf 68726792364093) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376620322962) (lf 9932767252) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12987084341976450695200) (lf 1099008059235991632) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408153)) (node (node (lf 10035172900632860393480) (lf 123158724870216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1126004372998078634) (lf 11946033202) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16846266603) (lf 3359067)) (node (node (lf 10537361547) (lf 14094426194) (lf 10537361547) (lf 10537361547)) (node (lf 127557845983368) (lf 7231952432688632627242) (lf 127557845983368) (lf 127557845983368)) (lf 1024117) (lf 95667175669776)) (node (node (lf 6510092321) (lf 74772159889416) (lf 6510092321) (lf 6510092321)) (node (lf 1108007568621101266) (lf 107757508788284) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1139548161054703836) (lf 9298167905236374257692))) (node (node (node (lf 1006739467) (lf 9298059832039456702516) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 972878684514353172) (lf 134702591025301) (lf 134702591025301)) (lf 1990885) (lf 3244331)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 573500) (lf 516155) (lf 516155)) (lf 139104396091627) (lf 3211625)) (node (node (lf 85837127663781805736280084) (lf 101161445752888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100949364644900102929432590) (lf 990889780731052082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880279) (lf 117657408552976)) (node (node (lf 126456052375686) (lf 1044909887320621064) (lf 126456052375686) (lf 126456052375686)) (node (lf 138003542139091) (lf 1098993765584617532) (lf 138003542139091) (lf 138003542139091)) (lf 2056383) (lf 105565330604086)))) (node (node (node (node (lf 1138821) (lf 138551351017536) (lf 1138821) (lf 1138821)) (node (lf 11745452175) (lf 9395896332) (lf 11745452175) (lf 11745452175)) (node (lf 68725718605853) (lf 1098997069488488516) (lf 68725718605853) (lf 68725718605853)) (lf 17248952545)) (node (node (lf 1206980094371930122) (lf 8855401025763917086774) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653869361651925142) (lf 1098959680724140052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274535) (lf 3195205)) (node (node (lf 810733704834072708) (lf 882782499154460684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13423386756) (lf 15570108486) (lf 13423386756) (lf 13423386756)) (lf 8855513644349823500462) (lf 3219847)) (node (node (lf 778273) (lf 1044956066809110620) (lf 778273) (lf 778273)) (node (lf 12396716473473078722576) (lf 1044936275599605816) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16846315739) (lf 98966515908636))) (node (node (node (lf 10000375941) (lf 131955220676686) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158069854226) (lf 9002893890470824935436) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1826911) (lf 118761349333072) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 9731956871) (lf 117660629778496) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 11140726822) (lf 12886417590) (lf 12886417590)) (lf 131957033582820) (lf 3490127)) (node (node (lf 1261038684136980500) (lf 12819251250) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 44535120437257) (lf 15571026024) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 9297861653864642740240)) (node (node (lf 1564815) (lf 9127378952) (lf 1564815) (lf 1564815)) (node (lf 7852417045) (lf 9002956965054864048184) (lf 7852417045) (lf 7852417045)) (lf 114852675792889672121417788) (lf 7600959364060951412764))) (node (node (node (lf 1140924421) (lf 8855256909476329340980) (lf 1140924421) (lf 1140924421)) (node (lf 64325255864371) (lf 127553281785876) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890961569) (lf 1098997070428012626) (lf 123709890961569) (lf 123709890961569)) (lf 3244315)) (node (node (lf 10035389081661512712200) (lf 119860592590926) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35738222026805) (lf 12348522552) (lf 35738222026805) (lf 35738222026805)) (lf 16040943787) (lf 3318163)) (node (node (lf 14698111123) (lf 14765514844) (lf 14698111123) (lf 14698111123)) (node (lf 1486246156383641610) (lf 8707691958588081111082) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 139104664461493) (lf 7896017190651223769104)) (node (node (lf 12953329809) (lf 7748515291257270468616) (lf 12953329809) (lf 12953329809)) (node (lf 1108007568553951382) (lf 1098986069003108412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056863) (lf 1425454))) (node (node (node (lf 2885902347) (lf 123157382692916) (lf 2885902347) (lf 2885902347)) (node (lf 134152566751380) (lf 9002839851673342902292) (lf 134152566751380) (lf 134152566751380)) (lf 133056612319460) (lf 3227955)) (node (node (lf 14161207443) (lf 8265123247394833252438) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 14764703804) (lf 1564859) (lf 1564859)) (lf 16980517101) (lf 3195245)) (node (node (lf 86322065875085) (lf 107758515437636) (lf 86322065875085) (lf 86322065875085)) (node (lf 1071978770998050958) (lf 118759604322360) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577650871) (lf 138548129792016)) (node (node (lf 12550791339) (lf 9002956938666584981512) (lf 12550791339) (lf 12550791339)) (node (lf 138003542139035) (lf 107757508804676) (lf 138003542139035) (lf 138003542139035)) (lf 1958079) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 123158724870216) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 129751768203276) (lf 16040452239) (lf 16040452239)) (node (lf 8389369885) (lf 1098989367538040902) (lf 8389369885) (lf 8389369885)) (lf 3162371)) (node (node (lf 9731940491) (lf 109963645616186) (lf 9731940491) (lf 9731940491)) (node (lf 4362543159) (lf 9002956945263654748180) (lf 4362543159) (lf 4362543159)) (lf 15638257831) (lf 3342661)) (node (node (lf 188423) (lf 1044912086343999500) (lf 188423) (lf 188423)) (node (lf 12027736550504854519879) (lf 127556905664586) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 13577380161132323242064) (lf 3506557)) (node (node (lf 188431) (lf 81372987424776) (lf 188431) (lf 188431)) (node (lf 133605361377491) (lf 8117477220718175928376) (lf 133605361377491) (lf 133605361377491)) (lf 16846119099) (lf 7084369465202851627036))) (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (node (lf 133602945179827) (lf 9002956940865608237068) (lf 133602945179827) (lf 133602945179827)) (node (lf 778319) (lf 120960775323728) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 11745222791) (lf 138551351017536) (lf 11745222791) (lf 11745222791)) (node (lf 67623924883483) (lf 107763548586026) (lf 67623924883483) (lf 67623924883483)) (lf 131957033566408) (lf 3342673)) (node (node (lf 1269787) (lf 13154115652) (lf 1269787) (lf 1269787)) (node (lf 128107668906181) (lf 129757942218856) (lf 128107668906181) (lf 128107668906181)) (lf 16577880275) (lf 105562780467216)) (node (node (lf 2214830097) (lf 127552476479496) (lf 2214830097) (lf 2214830097)) (node (lf 7852302357) (lf 1098997068683182136) (lf 7852302357) (lf 7852302357)) (lf 141304224719085) (lf 117658213859356))) (node (node (node (lf 110510650499205) (lf 9297996781644673400884) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538930286613) (lf 7748380189865518874644) (lf 33538930286613) (lf 33538930286613)) (node (lf 9445746397716005191840) (lf 1098999269853921372) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522845)) (node (node (lf 10805715085) (lf 119861129461846) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860085) (lf 12348686392) (lf 68723570860085) (lf 68723570860085)) (lf 9224444023324234301610) (lf 3473761)) (node (node (lf 8043618171440365453450) (lf 15839256684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128657491869899) (lf 8707809052178392956970) (lf 128657491869899) (lf 128657491869899)) (lf 134706416615604) (lf 9297996761853464100880)) (node (node (lf 1368103) (lf 74772159971336) (lf 1368103) (lf 1368103)) (node (lf 15034163414) (lf 115454224498748) (lf 15034163414) (lf 15034163414)) (lf 115457138689183988937637950) (lf 105565196386356))) (node (node (node (lf 11476770955) (lf 9298140896832749518900) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 1098959680723976212) (lf 65424633258023) (lf 65424633258023)) (lf 7047258181) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 115461539487826) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806208975238779568160) (lf 13153910852) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7584211023) (lf 3285391)) (node (node (lf 121506840682645) (lf 115455096930374) (lf 121506840682645) (lf 121506840682645)) (node (lf 62127843434569) (lf 1098979471933276216) (lf 62127843434569) (lf 62127843434569)) (lf 1693423836555280440) (lf 102265050841116)) (node (node (lf 15772115115) (lf 9003074032256896827400) (lf 15772115115) (lf 15772115115)) (node (lf 138003407790235) (lf 945863679390908484) (lf 138003407790235) (lf 138003407790235)) (lf 8658067569) (lf 1523770)))) (node (node (node (node (lf 1409359877) (lf 1753174) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 828739301948194828) (lf 1581231) (lf 1581231)) (node (lf 139103053766813) (lf 134148203872326) (lf 139103053766813) (lf 139103053766813)) (lf 3227907)) (node (node (lf 10537279629) (lf 123157785346106) (lf 10537279629) (lf 10537279629)) (node (lf 4362543157) (lf 1098997066267262996) (lf 4362543157) (lf 4362543157)) (lf 1908841) (lf 3293511)) (node (node (lf 12282159251) (lf 81370236370964) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 14764703824) (lf 1646665) (lf 1646665)) (lf 16175194345) (lf 3408255)) (node (node (lf 1319063) (lf 7748299118475156291592) (lf 1319063) (lf 1319063)) (node (lf 133055269986450) (lf 990893079265935416) (lf 133055269986450) (lf 133055269986450)) (lf 70926889492541) (lf 102265050841116))) (node (node (node (lf 9597689991) (lf 7084360467899201519662) (lf 9597689991) (lf 9597689991)) (node (lf 837769598330101906) (lf 9932603412) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1827023) (lf 1062970465587003472) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 1187857) (lf 9298167925027583557696) (lf 1187857) (lf 1187857)) (node (lf 138001260109995) (lf 14496907306) (lf 138001260109995) (lf 138001260109995)) (lf 7315742795) (lf 3359063)) (node (node (lf 3959644179) (lf 13556768842) (lf 3959644179) (lf 3959644179)) (node (lf 127557845983428) (lf 8707691956389057855526) (lf 127557845983428) (lf 127557845983428)) (lf 16309182643) (lf 119856431841296)) (node (node (lf 532513) (lf 8560117987306438590472) (lf 532513) (lf 532513)) (node (lf 1761367) (lf 8707908139066776682552) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228) (lf 138548935098396))) (node (node (node (lf 109960357789828) (lf 8855301945472603127860) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 828743699323617300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 876647) (lf 9003074085033454960744) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 5570207763) (lf 123159932829786) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 127555697705016) (lf 68723839311901) (lf 68723839311901)) (lf 1639371844329750628) (lf 3162467)) (node (node (lf 33537050976269) (lf 828755794152849450) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173398212746) (lf 9002839868166017318962) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 974963) (lf 109960827043856)) (node (node (lf 127005875298439) (lf 1098953083654291464) (lf 127005875298439) (lf 127005875298439)) (node (lf 1794139) (lf 129749620490300) (lf 1794139) (lf 1794139)) (lf 2105567) (lf 117659824472116))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 8117450179329202356244) (lf 135802102669491) (lf 135802102669491)) (lf 15906709733) (lf 3375425)) (node (node (lf 434197) (lf 9127583752) (lf 434197) (lf 434197)) (node (lf 11806492703664705568800) (lf 14497120324) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16175194343) (lf 3539313)) (node (node (lf 8117288054694580748428) (lf 129749620613190) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62127843434513) (lf 972885284000137272) (lf 62127843434513) (lf 62127843434513)) (lf 2056315) (lf 113260167282716)) (node (node (lf 1941675) (lf 7748299120674179547148) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029609626) (lf 1062957271447371844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056865) (lf 131953878499386))))) (node (node (node (node (node (lf 90119) (lf 119859653066816) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 107761535320076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555816989) (lf 990910678431400004) (lf 53332555816989) (lf 53332555816989)) (lf 17249050865)) (node (node (lf 15944059559947) (lf 109963377180726) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968418983) (lf 118757188567060) (lf 135801968418983) (lf 135801968418983)) (lf 16443547845) (lf 3522881)) (node (node (lf 85771907383428) (lf 1044909887320743944) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259681832964) (lf 655430) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16040911055) (lf 3506553)) (node (node (lf 270363) (lf 120960775348316) (lf 270363) (lf 270363)) (node (lf 12396716473473078771784) (lf 101160439038008) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599019) (lf 6862999529118679597084))) (node (node (node (lf 9463472261) (lf 117661569302606) (lf 9463472261) (lf 9463472261)) (node (lf 1974417) (lf 76971183144972) (lf 1974417) (lf 1974417)) (node (lf 1135030266232520860) (lf 990902974870585418) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178761)) (node (node (lf 5301739535) (lf 8043681241621995257920) (lf 5301739535) (lf 5301739535)) (node (lf 105565532897460) (lf 11140562982) (lf 105565532897460) (lf 105565532897460)) (lf 132506789404873) (lf 3244363)) (node (node (lf 963870385950048390) (lf 1062930883168428052) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453641) (lf 120960372670546) (lf 44535120453641) (lf 44535120453641)) (lf 1990771) (lf 6862891436130552741904)) (node (node (lf 1564827) (lf 101164197019656) (lf 1564827) (lf 1564827)) (node (lf 6241804309) (lf 8117513249515194957880) (lf 6241804309) (lf 6241804309)) (lf 114852675792889672658419804) (lf 8265006121918684200988))) (node (node (node (lf 747680011046158471) (lf 6863008549512073887796) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1482805) (lf 115458653700116) (lf 1482805) (lf 1482805)) (node (lf 106390194929471084095471648) (lf 990910679370924114) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424537)) (node (node (lf 10035389073414974177288) (lf 131954818023496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1126004372998078618) (lf 115460666966066) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906726091) (lf 3391835)) (node (node (lf 12550643867) (lf 14093639762) (lf 12550643867) (lf 12550643867)) (node (lf 1044953874296242312) (lf 828755795293700138) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 958517) (lf 7084360451406527102992)) (node (node (lf 10805813393) (lf 1044909887320457224) (lf 10805813393) (lf 10805813393)) (node (lf 999917878962176150) (lf 945863679390810172) (lf 999917878962176150) (lf 999917878962176150)) (lf 1153060609204256988) (lf 98967723868206))) (node (node (node (lf 1812045835) (lf 113261777895476) (lf 1812045835) (lf 1812045835)) (node (lf 101167217918100) (lf 8117396136133673811988) (lf 101167217918100) (lf 101167217918100)) (lf 1925351) (lf 3309867)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 13556596796) (lf 516151) (lf 516151)) (lf 16175177963) (lf 3228009)) (node (node (lf 85837127663781805736280076) (lf 945860937456959544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405532717199) (lf 882806686598266936) (lf 131405532717199) (lf 131405532717199)) (lf 16577880247) (lf 119856431841296)) (node (node (lf 1400875) (lf 1098953083654373384) (lf 1400875) (lf 1400875)) (node (lf 121510733439131) (lf 120960775323708) (lf 121510733439131) (lf 121510733439131)) (lf 2023663) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 1638472) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 115458116829196) (lf 16040452267) (lf 16040452267)) (node (lf 8389402717) (lf 8560280149878373056580) (lf 8389402717) (lf 8389402717)) (lf 17248952513)) (node (node (lf 1206980094170578948) (lf 7379562422871689527354) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651826838) (lf 972892978165727252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6912794663) (lf 3227973)) (node (node (lf 98966516703364) (lf 76972189859852) (lf 98966516703364) (lf 98966516703364)) (node (lf 125357748953220) (lf 16375513158) (lf 125357748953220) (lf 125357748953220)) (lf 1974385) (lf 3391869)) (node (node (lf 221207) (lf 1062970465587028060) (lf 221207) (lf 221207)) (node (lf 1728595) (lf 909828285167910968) (lf 1728595) (lf 1728595)) (lf 16846315707) (lf 8264952078723155656732))) (node (node (node (lf 13221601413) (lf 119861129461846) (lf 13221601413) (lf 13221601413)) (node (lf 11289920815357093109778) (lf 945832893065248780) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 794719) (lf 990907372917112912) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 13892722831) (lf 119859653066816) (lf 13892722831) (lf 13892722831)) (node (lf 12886417588) (lf 14496874534) (lf 12886417588) (lf 12886417588)) (lf 1080992019110461640) (lf 3178833)) (node (node (lf 1261038683465875464) (lf 12819300408) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 57729259970569) (lf 15839461484) (lf 57729259970569) (lf 57729259970569)) (lf 16846332147) (lf 98965710602256)) (node (node (lf 8191210140627507527822) (lf 9127460872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852499013) (lf 990910677626093624) (lf 7852499013) (lf 7852499013)) (lf 139105067245805) (lf 8855337961075482624028))) (node (node (node (lf 4899086345) (lf 7379535397975390371892) (lf 4899086345) (lf 4899086345)) (node (lf 33538661834773) (lf 129752305074196) (lf 33538661834773) (lf 33538661834773)) (node (lf 141302345441441) (lf 9003002015344788996178) (lf 141302345441441) (lf 141302345441441)) (lf 3375389)) (node (node (lf 9731956877) (lf 123159127523406) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026781) (lf 107764488110136) (lf 35738222026781) (lf 35738222026781)) (lf 16846250187) (lf 3375457)) (node (node (lf 12550627467) (lf 14764728412) (lf 12550627467) (lf 12550627467)) (node (lf 1486246157188947978) (lf 7748542331546732412970) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 138554908754148) (lf 8264952072126085890064)) (node (node (lf 15100813457) (lf 972885280778911752) (lf 15100813457) (lf 15100813457)) (node (lf 123709622509769) (lf 5369282620) (lf 123709622509769) (lf 123709622509769)) (lf 1007735) (lf 113261375242286))) (node (node (node (lf 5033517067) (lf 131953475846196) (lf 5033517067) (lf 5033517067)) (node (lf 134152768102548) (lf 81369229656084) (lf 134152768102548) (lf 134152768102548)) (lf 1876069) (lf 3326259)) (node (node (lf 12013756563) (lf 9298140915524447191126) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 15570108476) (lf 1564855) (lf 1564855)) (lf 16980484325) (lf 3244397)) (node (node (lf 121506572230805) (lf 118760409915460) (lf 121506572230805) (lf 121506572230805)) (node (lf 130856783569038) (lf 990893079265771576) (lf 130856783569038) (lf 130856783569038)) (lf 1112522164304265398) (lf 95667980976156)) (node (node (lf 11745452171) (lf 1044953869933412360) (lf 11745452171) (lf 11745452171)) (node (lf 138003407855819) (lf 118760409710660) (lf 138003407855819) (lf 138003407855819)) (lf 9445859000902036996286) (lf 138550679928886)))) (node (node (node (node (lf 80273610948740) (lf 131954818023496) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403384971431) (lf 134149814779916) (lf 131403384971431) (lf 131403384971431)) (node (lf 12839492374438441861148) (lf 115454224498758) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3187075)) (node (node (lf 10537246859) (lf 9298059835337991585850) (lf 10537246859) (lf 10537246859)) (node (lf 4362543159) (lf 990910675210174484) (lf 4362543159) (lf 4362543159)) (lf 16040911015) (lf 3162439)) (node (node (lf 450583) (lf 1062926485121916940) (lf 450583) (lf 450583)) (node (lf 12027664488512367419398) (lf 134153975529546) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 13577380161132323209296) (lf 3539325)) (node (node (lf 778263) (lf 7231790284410349322248) (lf 778263) (lf 778263)) (node (lf 120410953375891) (lf 8560199078488010473528) (lf 120410953375891) (lf 120410953375891)) (lf 9298289549712696230074) (lf 100066027552796))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (node (lf 102816485367955) (lf 1098997065730392076) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843423) (lf 127557845188688) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 13892706439) (lf 8043708263219759530048) (lf 13892706439) (lf 13892706439)) (node (lf 94902964506261946789871642) (lf 111062083518506) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1925227) (lf 3375445)) (node (node (lf 1946378259) (lf 1564742) (lf 1946378259) (lf 1946378259)) (node (lf 119310502109321) (lf 134155988795496) (lf 119310502109321) (lf 119310502109321)) (lf 16577880243) (lf 1179664)) (node (node (lf 4362346525) (lf 134149546344456) (lf 4362346525) (lf 4362346525)) (node (lf 1531287651155066948) (lf 8560280143281303289912) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 141304224719069) (lf 119857237147676))) (node (node (node (lf 79174032212100) (lf 7379562419573154644020) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325524332597) (lf 9002758786880050085908) (lf 64325524332597) (lf 64325524332597)) (node (lf 1153045214564941984) (lf 1099005866923688040) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359007)) (node (node (lf 10805715081) (lf 123159664394326) (lf 10805715081) (lf 10805715081)) (node (lf 68723570860061) (lf 115461069619256) (lf 68723570860061) (lf 68723570860061)) (lf 1941613) (lf 3490145)) (node (node (lf 1286173) (lf 15838576735) (lf 1286173) (lf 1286173)) (node (lf 119860593516682) (lf 828760191998033970) (lf 119860593516682) (lf 119860593516682)) (lf 1135041812513980596) (lf 105562780467216)) (node (node (lf 1324114369164140550) (lf 945830694041993224) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14564376776) (lf 14496170044) (lf 14564376776) (lf 14564376776)) (lf 2105595) (lf 109963242962996))) (node (node (node (lf 13624254603) (lf 8855446060660679245876) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 882786896194338836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852630117) (lf 3359035)) (node (node (lf 1220629) (lf 120959097626716) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601592) (lf 111063828348996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7584210991) (lf 3457393)) (node (node (lf 121506840682637) (lf 14496292934) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535523123217) (lf 882806686732550200) (lf 44535523123217) (lf 44535523123217)) (lf 1693418338862825528) (lf 105563585773596)) (node (node (lf 15771984011) (lf 81373255860236) (lf 15771984011) (lf 15771984011)) (node (lf 9224371956933029675210) (lf 118760409792580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553) (lf 113262180548666)))) (node (node (node (node (lf 4630585349) (lf 1785946) (lf 4630585349) (lf 4630585349)) (node (lf 1433745) (lf 7453313345080875483148) (lf 1433745) (lf 1433745)) (node (lf 139103322218653) (lf 1044950569250865222) (lf 139103322218653) (lf 139103322218653)) (lf 3252619)) (node (node (lf 10537246853) (lf 131953878499386) (lf 10537246853) (lf 10537246853)) (node (lf 466997) (lf 8560280123490093989908) (lf 466997) (lf 466997)) (lf 7584161895) (lf 3342663)) (node (node (lf 14429642899) (lf 945837291984273428) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453701) (lf 15570108496) (lf 44535120453701) (lf 44535120453701)) (lf 16175177961) (lf 3441023)) (node (node (lf 1319055) (lf 972858892499451912) (lf 1319055) (lf 1319055)) (node (lf 133055538421906) (lf 1044936275599687736) (lf 133055538421906) (lf 133055538421906)) (lf 68727329366109) (lf 8264979100320919928860))) (node (node (node (lf 10134560903) (lf 98967723868206) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376620331187) (lf 107762072190996) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1843297) (lf 1098999263142838352) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 9346855575561) (lf 113263120072776) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001260109979) (lf 134151828045866) (lf 138001260109979) (lf 138001260109979)) (lf 7315742763) (lf 3408215)) (node (node (lf 6107389979) (lf 655423) (lf 6107389979) (lf 6107389979)) (node (lf 118760746287240) (lf 7748515307749944885286) (lf 118760746287240) (lf 118760746287240)) (lf 9224480056519836713138) (lf 123154966773776)) (node (node (lf 794657) (lf 8707691939896383438856) (lf 794657) (lf 794657)) (node (lf 12618104422856248672278) (lf 9003056044246666379320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153060609606975724) (lf 8043708243428550230044))) (node (node (node (lf 109960827576454) (lf 109963242962996) (lf 109960827576454) (lf 109960827576454)) (node (lf 101716973740181) (lf 7231952420594004721684) (lf 101716973740181) (lf 101716973740181)) (lf 1594336947366314084) (lf 3309863)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (node (lf 68723570810909) (lf 129754720993336) (lf 68723570810909) (lf 68723570810909)) (lf 1639378441600868458) (lf 3309923)) (node (node (lf 51129237020685) (lf 860288695306485802) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 882803388063383602) (lf 1695823) (lf 1695823)) (lf 974935) (lf 8265042144118633463824)) (node (node (lf 100067236438150) (lf 9002920909869565952008) (lf 100067236438150) (lf 100067236438150)) (node (lf 67626072694811) (lf 134148203872316) (lf 67626072694811) (lf 67626072694811)) (lf 2105535) (lf 123157382692916))) (node (node (node (lf 13624369291) (lf 9297996782744185028662) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 8560172037099036901396) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 3408193)) (node (node (lf 3557007381) (lf 882780300131205128) (lf 3557007381) (lf 3557007381)) (node (lf 12953526433) (lf 120959433146436) (lf 12953526433) (lf 12953526433)) (lf 16175194319) (lf 3252619)) (node (node (lf 990879889489084564) (lf 118761349439570) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 62128917192777) (lf 8117450199120411656248) (lf 62128917192777) (lf 62128917192777)) (lf 8389615707) (lf 117658213859356)) (node (node (lf 1941645) (lf 9002677717688710758412) (lf 1941645) (lf 1941645)) (node (lf 9224371956382669815962) (lf 1098986069003206724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056833) (lf 109964048269376))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123158187999296) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11142328850567594819598) (lf 9395814412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389369947) (lf 1044953873959944260) (lf 8389369947) (lf 8389369947)) (lf 17249050849)) (node (node (lf 9887580933094851559428) (lf 117659958689846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 990873288056635412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1099008067021611204) (lf 3547567)) (node (node (lf 98966516703378) (lf 12818939916) (lf 98966516703378) (lf 98966516703378)) (node (lf 125907571875973) (lf 14093533254) (lf 125907571875973) (lf 125907571875973)) (lf 16040911023) (lf 3539321)) (node (node (lf 270359) (lf 127557845188703) (lf 270359) (lf 270359)) (node (lf 12396644407632502259728) (lf 118759604404280) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16980599003) (lf 7084360458003596869660))) (node (node (node (lf 10000343173) (lf 119860592590926) (lf 10000343173) (lf 10000343173)) (node (lf 131954281660560) (lf 882782497476739084) (lf 131954281660560) (lf 131954281660560)) (node (lf 138553297944732) (lf 8560235117180634153034) (lf 138553297944732) (lf 138553297944732)) (lf 3211529)) (node (node (lf 5301985295) (lf 9298059838636526469184) (lf 5301985295) (lf 5301985295)) (node (lf 105565532897460) (lf 11140644902) (lf 105565532897460) (lf 105565532897460)) (lf 132506789388489) (lf 3293515)) (node (node (lf 3825377289) (lf 12819152934) (lf 3825377289) (lf 3825377289)) (node (lf 57729259986953) (lf 134154512400466) (lf 57729259986953) (lf 57729259986953)) (lf 7852679219) (lf 7084252365015470014480)) (node (node (lf 1826971) (lf 9127297032) (lf 1826971) (lf 1826971)) (node (lf 7852417093) (lf 8560235107285029503032) (lf 7852417093) (lf 7852417093)) (lf 114852675792889672658419772) (lf 9298023790048298139676))) (node (node (node (lf 1122313) (lf 7084369478396991160372) (lf 1122313) (lf 1122313)) (node (lf 33538930286643) (lf 14496727060) (lf 33538930286643) (lf 33538930286643)) (node (lf 12987084341976450596896) (lf 1044953874899468370) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3490073)) (node (node (lf 10035389081661512728588) (lf 138551887888456) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1126004372998013082) (lf 14496972850) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15906726059) (lf 3490139)) (node (node (lf 14698127515) (lf 1769663) (lf 14698127515) (lf 14698127515)) (node (lf 1486246157188972619) (lf 972878685990748202) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8389566517) (lf 7379508356586416799760)) (node (node (lf 12953329821) (lf 882780298453483528) (lf 12953329821) (lf 12953329821)) (node (lf 9076798002144061571222) (lf 118760409694268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056891) (lf 102266258800686))) (node (node (node (lf 2885787659) (lf 117659824472116) (lf 2885787659) (lf 2885787659)) (node (lf 134152768102578) (lf 8560117993903508357140) (lf 134152768102578) (lf 134152768102578)) (lf 1990887) (lf 3359023)) (node (node (lf 14161191059) (lf 9298122896727891165262) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 655420) (lf 516143) (lf 516143)) (lf 16980484331) (lf 3309929)) (node (node (lf 85837127663780156267462668) (lf 1098983324787834936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130856783569098) (lf 101160438956088) (lf 130856783569098) (lf 130856783569098)) (lf 16577781975) (lf 123154966773776)) (node (node (lf 1342130966160039946) (lf 8560235080896750436360) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 138003542139083) (lf 127557845188668) (lf 138003542139083) (lf 138003542139083)) (lf 2023615) (lf 1490998)))) (node (node (node (node (lf 1138823) (lf 113263120072776) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 14496661516) (lf 11745419407) (lf 11745419407)) (node (lf 6510321693) (lf 9003002007648207601732) (lf 6510321693) (lf 6510321693)) (lf 17248821441)) (node (node (lf 1206980094371930116) (lf 105565599039546) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653868811560468630) (lf 8117513229723985657876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 3260741)) (node (node (lf 1237015) (lf 945832893937762316) (lf 1237015) (lf 1237015)) (node (lf 125357748953220) (lf 13556645962) (lf 125357748953220) (lf 125357748953220)) (lf 62129856946281) (lf 3416479)) (node (node (lf 516123) (lf 76974940848136) (lf 516123) (lf 516123)) (node (lf 6107619411) (lf 7748542339243313807416) (lf 6107619411) (lf 6107619411)) (lf 16846250203) (lf 8855247889082935050268))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (node (lf 102816619602099) (lf 1098955282677547020) (lf 102816619602099) (lf 102816619602099)) (node (lf 778331) (lf 1044950569250865232) (lf 778331) (lf 778331)) (lf 3178765)) (node (node (lf 11745222795) (lf 123158187999296) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 101166478721066) (lf 1531963) (lf 1531963)) (lf 128108541542600) (lf 3211601)) (node (node (lf 1261038684136980488) (lf 1564732) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 57729796874249) (lf 16376332404) (lf 57729796874249) (lf 57729796874249)) (lf 16443662547) (lf 100065222246416)) (node (node (lf 1318945) (lf 115457848393736) (lf 1318945) (lf 1318945)) (node (lf 6241689621) (lf 1044953873154637880) (lf 6241689621) (lf 6241689621)) (lf 139105067245789) (lf 9298059818845317169180))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325524299827) (lf 134150351650836) (lf 64325524299827) (lf 64325524299827)) (node (lf 1153045214564942040) (lf 8707908153360427843666) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391773)) (node (node (lf 9731956873) (lf 131955220676686) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311931) (lf 12348604472) (lf 68723839311931) (lf 68723839311931)) (lf 16846250155) (lf 3408225)) (node (node (lf 14698111115) (lf 15570821224) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 990885382684540970) (lf 129207314800843) (lf 129207314800843)) (lf 1135041812513980596) (lf 7084387473004291375120)) (node (node (lf 15101075617) (lf 8560172030501967134728) (lf 15101075617) (lf 15101075617)) (node (lf 123159866687688) (lf 14496088124) (lf 123159866687688) (lf 123159866687688)) (lf 1007711) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 138550545711156) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 945837291111677972) (lf 1499191) (lf 1499191)) (lf 7315726437) (lf 3424565)) (node (node (lf 14161240211) (lf 8855446081551400173658) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 15838576700) (lf 1564847) (lf 1564847)) (lf 1135039063399416036) (lf 3309933)) (node (node (lf 121506572230797) (lf 990899676537126980) (lf 121506572230797) (lf 121506572230797)) (node (lf 1071978770998050958) (lf 1044936275599523896) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7852597305) (lf 98966515908636)) (node (node (lf 15772016811) (lf 1098997065461956616) (lf 15772016811) (lf 15772016811)) (node (lf 120410684874907) (lf 1044942872669372484) (lf 120410684874907) (lf 120410684874907)) (lf 2105473) (lf 105565599039546)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 6567788564747913576460) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218715) (lf 14496170054) (lf 139103322218715) (lf 139103322218715)) (lf 3195139)) (node (node (lf 86321394720901) (lf 117660227125306) (lf 86321394720901) (lf 86321394720901)) (node (lf 466999) (lf 1044953870738718740) (lf 466999) (lf 466999)) (lf 16577781927) (lf 3211591)) (node (node (lf 712727) (lf 12819005460) (lf 712727) (lf 712727)) (node (lf 12027736546106405347334) (lf 14093533264) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 132507192107241) (lf 3359103)) (node (node (lf 86441664369572614215221262) (lf 666607516339306504) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133055538446547) (lf 945857082321141816) (lf 133055538446547) (lf 133055538446547)) (lf 2072701) (lf 7084387479601361141788))) (node (node (node (lf 4764803079) (lf 138553498501216) (lf 4764803079) (lf 4764803079)) (node (lf 133603213615283) (lf 97866467393556) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827035) (lf 134154915053648) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 13892968591) (lf 8043744292016778559552) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 11409162282) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449976939) (lf 3391829)) (node (node (lf 3959660571) (lf 778310) (lf 3959660571) (lf 3959660571)) (node (lf 128106595131529) (lf 134156257230956) (lf 128106595131529) (lf 128106595131529)) (lf 16846315731) (lf 113259361976336)) (node (node (lf 6509830173) (lf 7231952413996934955016) (lf 6509830173) (lf 6509830173)) (node (lf 1531287651155066900) (lf 8707854095871248138296) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 141304224653533) (lf 123155772080156))) (node (node (node (lf 900799099506311300) (lf 105565196386356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 6789203541226405904404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1153045214564909216) (lf 1099008065946943596) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3490079)) (node (node (lf 720655664502898824) (lf 131955757547606) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738221977629) (lf 14497022008) (lf 35738221977629) (lf 35738221977629)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 15944730714125) (lf 16376127604) (lf 15944730714125) (lf 15944730714125)) (node (lf 128656686538890) (lf 7231952437086679138354) (lf 128656686538890) (lf 128656686538890)) (lf 138554908639412) (lf 8265006115321614434320)) (node (node (lf 100617059360903) (lf 118756383178760) (lf 100617059360903) (lf 100617059360903)) (node (lf 123159866687688) (lf 120952453726268) (lf 123159866687688) (lf 123159866687688)) (lf 2105591) (lf 1474612))) (node (node (node (lf 11476787339) (lf 9298167918430513791028) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 7748515297854340235284) (lf 101717107957927) (lf 101717107957927)) (lf 7315693637) (lf 3178813)) (node (node (lf 3557007381) (lf 127556167467103) (lf 3557007381) (lf 3557007381)) (node (lf 96718788228421268288241696) (lf 13153992772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7449731119) (lf 3482023)) (node (node (lf 121506572181645) (lf 120952655151174) (lf 121506572181645) (lf 121506572181645)) (node (lf 62128917192783) (lf 882806687403638840) (lf 62128917192783) (lf 62128917192783)) (lf 1693423836555182136) (lf 109961632350236)) (node (node (lf 1053944579064422538) (lf 7231790286609372577804) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8191345281055680184474) (lf 990899676335702084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067521) (lf 119859250413626)))) (node (node (node (node (lf 1409392645) (lf 1835104) (lf 1409392645) (lf 1409392645)) (node (lf 1974447) (lf 828739302619283468) (lf 1974447) (lf 1974447)) (node (lf 138553499295962) (lf 1062964968028782662) (lf 138553499295962) (lf 138553499295962)) (lf 3293443)) (node (node (lf 702640716170477700) (lf 138550948364346) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532537) (lf 9003001981259928535060) (lf 532537) (lf 532537)) (lf 7584161893) (lf 3539273)) (node (node (lf 12282159239) (lf 118757188689940) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 15838576720) (lf 57729259987013) (lf 57729259987013)) (lf 17248952557) (lf 3506559)) (node (node (lf 1564833) (lf 8559955857719852957704) (lf 1564833) (lf 1564833)) (node (lf 1089990970954113170) (lf 1062950674377605176) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 68727329366077) (lf 9297996768450533867548))) (node (node (node (lf 11208302727) (lf 8264952088618760306734) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177462849682) (lf 9932685332) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12987084341976450695248) (lf 1062977062656868432) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522833)) (node (node (lf 18143082815497) (lf 117661166649416) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260044443) (lf 101167015591986) (lf 138001260044443) (lf 138001260044443)) (lf 7181262891) (lf 3424599)) (node (node (lf 85232590957988797898440714) (lf 1564752) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127556839309448) (lf 9002893904764476096550) (lf 127556839309448) (lf 127556839309448)) (lf 2007157) (lf 131951059927056)) (node (node (lf 4362346513) (lf 882780298319200264) (lf 4362346513) (lf 4362346513)) (node (lf 135804250415315) (lf 9003074058645175894072) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975708) (lf 8855364982673246896156))) (node (node (node (lf 109960827576452) (lf 8265042163909842763828) (lf 109960827576452) (lf 109960827576452)) (node (lf 134702591025331) (lf 828743700665794580) (lf 134702591025331) (lf 134702591025331)) (lf 1892581) (lf 3326247)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (node (lf 11658900734477227950108) (lf 134152767569976) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 1639378441399517284) (lf 3342691)) (node (node (lf 51131384569877) (lf 909832140437930040) (lf 51131384569877) (lf 51131384569877)) (node (lf 44535523139655) (lf 1098976173398392882) (lf 44535523139655) (lf 44535523139655)) (lf 974903) (lf 9298059812248247402512)) (node (node (lf 126456052433063) (lf 945830694042075144) (lf 126456052433063) (lf 126456052433063)) (node (lf 104576584825608357357961242) (lf 118761349333052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439) (lf 131953475846196))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 9002893894868871446548) (lf 135802102669479) (lf 135802102669479)) (lf 15638241477) (lf 3440961)) (node (node (lf 99516339626131) (lf 74773166604296) (lf 99516339626131) (lf 99516339626131)) (node (lf 17248559289) (lf 127556503011396) (lf 17248559289) (lf 17248559289)) (lf 16175194287) (lf 3375481)) (node (node (lf 990879889489084556) (lf 990907373118521426) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 53331750363153) (lf 8560172056890246201400) (lf 53331750363153) (lf 53331750363153)) (lf 8389615675) (lf 123155772080156)) (node (node (lf 15839084684) (lf 91268860657676) (lf 15839084684) (lf 15839084684)) (node (lf 1810525) (lf 972892981386952772) (lf 1810525) (lf 1810525)) (lf 8657969249) (lf 1572928))))))
set_option maxRecDepth 524288 in
private def p26086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef21b1c43306c535d62168442887f10b421f4441885a110259ec1c3167935561758d54820f10dc0834457886a115a180c2e9060134c61758d309a0b07046824d738c06336268bc4bf1a2d32ae0168caa993311fc64c4c9385d6324a640c41b19010866177821887eb10dc1fa436988760da21b3c43b06cd0db621d836c85130bb4144428d85da0a32147c2ed051d0b2617582c885870bac16142c185d60b021e5c43907950f2621c83c8878f10e41e3428785da0a1a145c2ed05150f0e21c83c2878b10e41e24453886a114a1fec43707f90fe621b83f887ef10dc1fb43fb886e0fea228c43508a1113e21a844e88ab10d422a4ca9887232a2659c2ed196535c6017866a9adf04ac6b6c6d10c8b1c0c3224d6b8a222b4a6b4c3e50359359e233854e8d831b5c36046718e0619c26b2c1eb058129560a2817894a3294452a4d6382f2051c20f4d61808202bc0f04d5f89060c4210bc5ed042e06b2637c5890b06090a057c0b3015e005259ec42d0c06110a546c14d18dd294e52983ab074e29e2529ca8d07662ffa528ca5114a60ecc59e4a5187560e9c5284d41881e35026aec1b5059a04dc0b14c01875630026adc14f015206b2326c1370862355c1c786c30d8a1c64387864d0d7a058c0c383bc9ab311ec25746538d0e194a6a0c1c31a81355e09e8581071e0f7a6aac589058534be6978af9147a0e9457e4447885a111a6a9c029061d354624984ae89f313ec27c846a9a9f1b44380c7030e01353621681b7081e110a3f1c29f052e1f8a6a5c09b0301352624984aa9a8f00fc626c02700a9303e54f8c0f075231326a2c5d70bbe16ea6a1c53b1a852f8e0a1809502f12d0630284eb0b792cfe21c85670791295652a8b4107522cfa5e5ca7317c60ea45e54d4381e20e6a6a0c42d0c06110c66d82f89a7f134423542c585d60b1269ec0e7073934ee01381051a73004402a4d37886e10e41cb4d35892e12542f64d3381ce0e6a698c589058934be6978a4507422922697c3af07522c9266ac60519a90c0630483008c571b9c365862a9a5b009c02d4d2b851a34a608f805a9a4f124c0ef42078146081a163c2eb058d34961758589058d348e0a2817e9a43141c281846a9a3f019c0f444578c16115a68ecd1d180e0c9c5f64d1d865a0c846104d1b8cc218ba423c29d052e0a7c42345f38be616a268cc2eb0a5a14c41614d1780da07a2348c6cb0d213456290851b0bd9344e23084630b2903f607e81629a23178c2f085df03b20a3c0d482189a1f0ba430781cf0601343630784549a1718242e04d0989ea0b9c05182049a0f17dc17b4d05885a17fc1c184448b8b026c04a85c500820052681c47706093406060876699ff11d42cf84de99f7183c67d4cfd80da079a334c7090cd133ee21a81cf08ad33e605680d699ef2c0423a8b0297f733dc5fd8479188533de23a847717f909d617282748c4f189c3454cd985c2336267ac01d060933ce03a835499e3051c0a1835499df19ec333c7190ccd33b60cf81ab01ad193e387864e99d716142c1846a99d301d41ab4ce785d20c02672c47d0955338e2c3841b0b810dbe21d80b706dd338603a835899bf106c2e14cdd885a070c66c844519b71a0c36ac6d70da933660e182fa99af0bac2c88cd589f217b2669c43705d6164c2f64cd1805e0c32667c53b01e208fa0c1c52b0aa506060c0819903051b6e22e86db09bd333624680390631332e03d846503ee33260a480148c4f1c2c3134cc78b1217b2376c54309b1190635d87190c81187630e86ed09b5331634a86888db71ba438486da8c2b185436d845c9987144425d84da9983039400a4cbf8766298a65ec4bd09b532ee2cf845899730c1426f8cb78d1a32d637e86ec996715ac091828a99630f841ce46a18d421c243444caf801e002c02c4cad82ee0412655c463062132a62b58123078d329e016830c994b05740474ca38aee328632386d70e09043619c805c820f161c1fc405f821a0034083405d80be002402e4c9f886a115a270c27d09bb010c0f1445989c2116426e410398c6040a64ec4bb09bd326e268807f06ad3266199830e992716441614c7b88d6142c29685ec98c7038c07081ac8cb7324c32d436f8a120dba2e2c16b02e202540d680e118c5170e2e185d50b89318e04f801502d605c4631465f84c231ea1b5c43b06d5188e311865e8d371b2c34d4c978e121a8234ac6150d293256072810899271c2437046618e121982648c0130215323e34b86a2991b12f40f346e38002122418b46198c321b8a34bc6190d2d322e25d834a991318843324c878d421c2437446a78be61452335c4850621188631086a68cc719ac37e86628c771b4c37b863a990b047409080149907047c08d80149903161c0a383f885f30b8417c4c7f80ee082c0fb4c7d84ba155e072823e8aa3155c231855098f7039463cc531047d31de0cd81a102fd31d60a1814706b1176e2ee85db02da05cc0d64c73833a068c0bf4c6d875a0e845d54c6b863e0cb44eb4c6998d231b46354c7195a62b9c1238ac298db31b45784c6f8bba17540f882c698d331a412a8247159131b61258ac098d72b2c634cadf049e2afa5b7cb6f0a222dc2633c8c307061d6a632c37d06e62332631c04303593186016831098bf00ac085498f931e317c00c89f498bf264c4c7c01b003e263a62ec1c305ed) (q (ReplayFast.packedGroup 6 0x19c0444ead8a222312755c2eb05de3aa6268807f03ed1a5e49382ed05de1a5c22f81de9d4f12fc1a54ea5801a0c42750c00906211a5e75089268c2f1a5c30b4ea38a521852750c2ed05de0c4400481dc9d3f0bb41778d269d3b13146704e9b80ae3a66007809e9d2f11fc6bb431389120c4a74ac3e119c13a4e03684bf06993a46034808c9d1f0ccc2584e8d890a3182745c33306113a26297854c9d0f0f2c1ea4e8586663a0e23f83089d030bac1768e7f81e214ec1214e7d898a13ba73dc47f0666329a73cc47f18c132660178c9889b332d426c4853859a214a68fc06701191e4615884bd1a3d1e1e2dc85508f0b1e1c3c282cf0f2139de1938489006e0c6273ac4851aa539ce0138e7181ce0422737c4851cdb0cd46a94337866e11fc6a94e6b8a5e34f2151c2ed05d20a8a734c2ed05de399e01f81dc9ccb0b8c2bf86569b1b18040df8d8c8a6b14e429a45ab8afe16aa731c485194d39860e684568d53070405286a9088d397e0a8859307f1341e2fa8d06815302a405580149b0f361c17d46d7839e1b5a72ec569051d396e0e68c9e9be307041bc8df09cb3045c2ae83bc9caf08a429f826a9cab320c00a823105151efe1be83710f7d1eb61bb87ac9c9f0a5c7274e5382460f2a728c55d0ae5393e08a8db69c9b05040bc40eb81de03ac0d64db78bf606f46db45f38afa101c2f94e4b85d605140d64e49816a1c7a723c145058d37a60268de89c8b142405b836c9c8709147158c689c8300bc0844e3f99de081271ec1451a6138ee2988552896706fc68486010cce19ec17d40fd8272102407e44b18962117c2594e398c76031a6f6c1451bd938de0f582c68ce704642b081970ce609d271ac4810a9d38ce01a81d49c6306a41474e2f809a04ba323c6470ce538b62ef85650ad634cc1fc46d382360a1a354c3610d521b4a715c0e5047538a609183c89a0f35d468385a89c4f052c0d64e2587f6068c1b542b7856e16a2711c1a307f518861b18361091218841a64e2180420c140448e1f8c6e1a4a70ec1e9006a386e00386649c3318643454e13830231cc0bf8e1301ad385e2f185c09c2b07246df4e13804e01446f54e11804e0422707c02d1abd38362c881f3058d37461758dd09c17009c652801494e32fa453883b3178d38260138e07994a0152702cd071ae9380e014830a9adb191433f82fa9a9b06dc07c8d6d1a9938060138dff98c604226fec147083205fa6fdc46108d2154a6fcc3cd072d37de23e85529beb083c146416585f205946f9c6510d0537c605280c69af3181c6bc4def808e0cfa6f6c1eb1a4937ae0a08143002937a608a812e8d3f051c0bf463f8c7e1a7a6f3c52f1a6537960d682830431378e0a28d249adb35b40984de1890a154a6efc5d70bbe17026eec6370de1376e2c28dd983ee07fa6ebc6070b1217026eac5f7059e36326e9c5630bd937462c682c50a6b14d42f64dcf89ee08126e6c1c71a45372e34186d5088d188631086549b9300840464dc7899e07da6e2c591058d365e16d8d969b87075c1468dc18bca08626dfc60b08a936f62fb82f90b5636ee36f867c9b7301340644d7b9af6144a6dbc4471ada04ba6dac02d0615194e30086529b6718ec2234db183de134a6d7c2f71aca04ba6d6cc83051936ae274846a9b53026404980149b4f10a41fd4d8589e636126d2c02b013d363617c8d87018d194e6c686fb0a250ade3298714827b04f42c082b69b47124c6d0c03f03c1367e27f85229b3b124c0f04d9b89060c226ccc117025d365e2fb82f89b2b051c1fd4d938346035a6c8c0f902c5363e1b685e5079136360da8d8b8c020be26c4c41908a9361e31e86829af310746bc4d85814a0d826c1c47d095d360637985149aff161c1fd46fb8d0a1bea6bec1cd08a935ee37c84469af3072422a4d658c8e1a0a6adcca500b1355e1c783de8df31b5437c4d2b84420172686c57d07bd341e36f86ce99fb18ec0644cdd8392327a66ac1170255329601d803d0359317623d84aa8dbb065c36e471f89fa0db238ec47b1a911c6e27e85228e330294064471793260eac4da470f81e214ec120410b8012004408545c58056171210bc2ef042d1936204864c8e1b0bb4695470b94a6302a221c5fb0885007e00f8ca48e130b8466e470385d6359237ec4371ab51bde2178d568deb161466a420785ce081a36bc4351a191b2e1708d068d8f12fc67e42fb85c20bea102c2e70409111621684448d0f0b8462e42f785c20bda17ac2e105e90bce17082f286c310cc1b0464b8d0e192a342c6870d09192634386488c7f1a1c31f41978dae065a328c6d70ca11aae36b86aa8cf31b5c363463d8dae18f2323c6d70c8d18de33c86368c5b19e4316466d8cf219b2003c6cb000d18d636586348de71bdc37a46a98dee1aa2337c7030cdd1afe38186be8dbf1c3c38646c58e1e1b1235bc70f0d6d195e38c86568c3f1c6430f46c38e321b0a35dc7190d7519d638c86748d931bcc364413f8dfa04fa358c6fd0d611a9637e86a48c671bf431946af8e161aba309c7090c25174e38d85d28dbb1c7c2e946598e3a174a32bc7170ba5117636f845c8cab1b7422e41978cae065a325c659032d187e32a8196827f192c09f40078c3e001a30dc61b000d185e30b80068c27184c0034d77805e0c4215ac2e305690ade17182b687bf10bc1ef43bd8862) (ReplayFast.packedGroup 6 0x34124fac2eb13e9327623b8c9c998711bc6614443885a110a6c4c1c91b11365e0da8d96990307246fe46878c061a1a21bc43719013c66191832915e53c5e40c8379103d32360338c8c9e2b0f841ac494380d2250c3094f13990a0f22709c1c51c2538a62b58e289e23123c24885ec9e1f14c412f85529e1b11fc65342758abe09d2785c1eb0f7d3c2620c8e149e0f051c1fc4f05839211424eacf05065e0c8c4ea4f05983a0c944f34beb898211ec2354a9d953a1d9c1ba88cc953b0dfc1b887608ed32a741bf837d0ed12a763b3838111c12766523824d158d273e0e280ab035927261d683b31539271e4e389c913c60c9c4ec49c9938e274c4e48323139d271e4e389e317d627624e3c9d3138d2fae4f1832f17d52fe658e8325161527664ec8bf893c70cac4f14c19863e0ca45824bef97de0c7c18e8c4097df308c1948c1a93c70cb41908c1893b30cbc1928bee93a727644f1831f13a52766194831d13b13c0e0d381a51e0314d4120443b887602b40d64eff837604aa77ec40f15293bee268807f08360d6271cc50108d5341605183831c723412384c6030e110d8e052837b09e60d8a77cc5310a993bde03e83e906b13bd62ec85e10b75389e21b8e269de7071c6734ef18732118c7524eef804a00fc34e44d989b21a32776c25d19293bae12e80e51dd300ac084469d81a20152316c62d0d393b9e6a3833e9dcb04ac6b282f69dc709dc0ee4eaf8d2618dc7574ee186be38fa76fc0271a72042216fc53104c20b7a76ec53105bd3b6e0e1860305f6336c59e4e1f9c3e0c12768c379014a07046d980c89d93009c758c03f00b53a0607282408df31be42894e538a62039413082409c7f00e424683169a9f06f42fd8d751a9e15da71dc35f119938ce2418d769c5701fc268835a9c3314c41204dbb9d1a16f22d3cdbb0b4d364e298855499b3029c6e744f78c06336405384f71c7d360630084f3037e0dec663ccc705f534de2ff83831a0a145637c8514998f36043404cad9b7616a2645c52f1a6d292e0738398947f13141a947bf8b26054416347ad885a10342a184431a9e15ca3d5c7bf0f5a1eaa4fac605198d255e70c84a292a703ac1cd494f8332364a4a5c5e50a451c5e2628356863313441ac4017805a00a4017848509060c1c23f87170016005c18c83ab166a2c84197880c92870124043493f80d2022218cc319149524e606e80650c250c664c9846d13ea0c645268a4f08c229041ab835d12721ba434a892f147d24e652185110a86116230bc41f028e10a21c8c14707f90c665268319192e1ba46618a42863312ec034834d071e0e4451f8489064e00dc30b8318926b01a4645492f89120c9c01b8316925712241938ec8925309dc0f149178b1216f2483c48b1c65220e13b823e90ff177c2eb887b8a9616f243cc56b1ca519de0f8814d058119b61308e3a8ccb0f8469e44458c06111222ecd970c3e19ea0b2c1b502c90b7e2dc8e34854712f426f42478d0a1c1a011ce2b1262241c12382a3125a008c48b826312ae00ac1d383ad1286252c0738cac80470914497892b033e069407a826b10f205540be82df0b2e21fc43d895308ee008c06c8697056212f433b854d08c211f44a7848b08ba14a44a18e95127201b468b86651db6001a22ec22d0cda117243dc4810a9a19de29783a912850b7e06c887b12a63b4424085b912521534158852505be08b4334867690f721ec25a84bd1d0121ee23b802310f521e6011892f0752250c297887912523b447588953096a118423b854d0b2e21ee65c893f063a24d243cc2eb056203e43b948458bfa1e562b987070d0a0bea3c9c5fd05f5091e483892b048e07f4495869704e20a4417582ed05d2211414f884710f221ec441854312ae1e544a1892f07420b544a581770f2521ee4a9892b0b2e24bc13382b10f2a24a44a1887b0a52037c3748669045521fe4948eb110fb1184234854c90f711dc75884b509bd1e564a985e30bba0694073852f073a1e544a583fb1d5624a42e082eb05da24bc2d182b110f91e560bb892f05d60bb4174879510fe0b3443d484592561a5c138829105d60bb448b83a90766250c4ab852f125e0994422855305621184740ceb1125137560df8dd48c47188c3494e2b9d0224c44a18e2b1dbe255c1308edc9dbf24c474083a7128538ae17582ed1c5608f4298895712620ecc48b4edd8752245a76dc03912693b662338463095d3a6e0128e9a9daf0034009809e9dab0c6c02e4eb185d60bbc7584965874e2592769c02501a2015a768c2eb05de131c7584ecf85de3b3617482269d9300dc7644ecb809e18ac2514ec986be0c5a676c4890945323e647834a924f0bbc1748ced044d23e6297839a8d2f249c74f86968cab1a6c32a46978d2e23e44a78473126123e634b88f9124d3b1e23284ee9d8709b476182669d8b12042a6846909dd3b0e17582ed1d8303941214ebf822e394475ecca1025523e647c89309d7712042dc854c9d730bb41748ea38fc60aac49648f9926a253c17682ef1cd223e40ee81df1d66003c008846508ce24ac17582ef03ee24a401b831f091233d43448695062e0c641ae83bb06ae0e6c49c8943097e3a8a2a7c4690a9d0a8e151892c848f091c4974eb780420c1470f8d1e9d6b002400881089d670bac17682ef03ba0044121846703bd3ac603981f69d5f))) (q (q (ReplayFast.packedGroup 6 0x4c481350298bc217642e050278a9238e2812c8b1115e0df445147b98f720dcc3d850238d9a199c66c4165826e0592810c5e10bb21efc80fc4210b81407607f8f8496eb3da4194832316e93e3e14b8f8e9f7f06ec14f901a9ad306f47df4b858bd617a40918d6910f118b65c2862d1371091e2fe824705f53e560758398951f17842ec8f94830b17ac2f4818494f72a3c1d38a7a9f3717842f28f9aa037180417d50198c02144a80bc0e50209405624a846a9af70ddc6bd50138bfe35ea77ec0f91df940460a981aca01f066c0d480d68f3b403c16782db0f39403e45082cd0f85191e3238128a01b118c1204fd5848609aa728c5071ca215247fe4e518bc217642de81310a9234826d3c14b1b4d364e2408d928eb31c943ac4d918bd617a426581f71faa01dc0d64d078a8610346834247848e15d20eac70f10f100e601c81d49943045c6508e508e9f104c6c8472781ea04aa392c7250e4e0b543a746cf853a1b3a59fcb3f08d5402e2a4826a8f4f0b4416987a6975f17f45d75009804a027a0b4c0f702d11c9616782db0e49401e1238e50a00b06ec0d88726a0072e6461b856f1869400626084ee9fff070c2234ffd89823fee276846a9ff33cf400a4ff78bc23f04275813109f13fd6078839c9fe7105c2dd4ff1853a0a7c3a24fef97fa306c19089e49fdb2a743ad4feb8bc217947d5c22f1f560b12798cf31193d015e01280569fd3066422a4c7b899631ea7f3c5e10bb216f236dc4bb0db53a660048e989fcb12f465c4fe383360a327e1c9e11f862e627f0c0ff02f12ebe2f888ba863f2e1c5d7831f16f53f7e168888c8b5710442d54fdd845e19da7edc5490466099a79ec5eb0bd203a479e4fd983e202027ebc60105ed3f5603d8fc49fa70f6456b4fd18f4a224416a88ba9f9f0b3c3cd4fcd859a227a7e5c0e702093f2616787989f8f02b41b448b98bf617f445c4c17815601124f6cc1713af27b4197832313ad27b64f683251841305e4f08c17064e30d2445c55d0abe222a7e2c4cb03ed3f0e0938a849f6f11f47c14b5b88be3eda5aac24d16b5296e5b98a5b04a22d527e0c54916811e7e16582d705b21e7a7dfc1b10f493ef600781f69e972fd461583a1186505a616b8f4b1be605a27ddc8b1115e0ddc4544fb988f63e0a7dbc4610a153ed626483569f6701c403781ac9e2f3c5c39a4fb18012002c05c4faf861e271a7d6c22f1a623eae0d0828a9f53048c7bb828e9f4f004c0824fa3852e3e8a7d2c29f1f210ede1c783b69ef704e40cb4ebd822e157414e8f7a8aef3af42bb4fa38be206c407c8fa18a863e3a7cfc0f90edd3e761c988789e3f08dc78f4f9b8a9214f207ec2d701f93e6635586829e9706d416b82f697df2fbc7a54f97872614f27bfc7bf08411b2e0da82db0d96091c7bf4f95883a17027c9c46708d2142a0b1c1b102c60bda7c8c0f903760b6c20986cb02c719fc34186450ca2058a7c7c1150abe3d927c6c28b0512047c0f046cf8bea03dc20886ce8f5b06f43d64f8b81f23d927c4c1451aeb08bc16246cf836235d436886cf0c8a193c0b1c16302550ede72c83b70d6e1af22e9c6c50ba53e1e24784aa9f0b17ac2f4816d020202a40d64f83891e12a271cc5051c713e0611b82c49eff17c42a185729efb17ac2f48c6302093b9614c81bb1dc93dee07d85451ec93b9607b82d71dc93de601581049eef14ec2354f7584660a2a2bcc259165d15d62bc85c90ae93dce0a3839c9ee302e40d64f4d87923d341e148638a8a218a7b7c54510dd3db661a8bf5063e305a702c0fb0fad36be08b8dae8fd31c0472885730abe1fa22d5ce050b553dae09186fc9ed32e745c2831f16ed2fbe5f78c1106462fc20b3c0f902cd3d9e20d8d949ecb3af42b94f6390860de44204f618bf6111a7afc3cd08ad35be6b784409ebb08bc6594f5b82460a3a78bc43d1e2d046608c83bc8f1f03e407d878e8c9b03e4326462d806e39dc316804e9eb30c7457f4f57845e09aa7aac38f07793d4e7a48b1c9ea3104416d86869e9f0f347144f4d823a0e727a5cbef17f93d2660c8af69e8f08bc6984f45845e34c40d0828e9e87045413a4f418bfe111a79fc5ff087d347620b83fa98d73474635408f806e023c6764f3d81da06b2650cca1025d3cee2d1859f17713ce623e847f13a13cde0a8814907393cd60978ca10ae53cce091828c9e63066c1e4487b8336327a0c3c1b505b61b2a0c2c0eb0739059e0b3818502d104c62f085d910f504b609881870259058e0c681629e5f0a7c451484b8bfa36ba39fc29d052e212a39bc73f0e6e3cb61bb873c9b5f06ec6d74ca38e1e0a3a5f5c03d07950b260a882c88cb7157c6518bea8c4f00d431344a38cb6128a635c9ed18d6273230dc9db13e20c7c4e8413f827e186a315c8350c562022795ca7d13922a82794c00b001e016a793c55f022a1b72792c03f007a0a3a791c5fb037a111a59ecacd167a269234dc65d0d363332790c9b115f60c845844b3d86422b3a343cb3d19b61a1a315c6031b961a1a047c62b009d022e04780030115189e00e804f0c4e33d278fc14505893c7610a850a9e3707140bc4f0392ae0c126f4c6230609322e231845f04ee24a4008824292a7322c4a94673886219ca65cc47719711eb62f887ac8d530de43544beb837237a24f1c48f17d5274e4f189d29bfb03b47814d058382) (ReplayFast.packedGroup 6 0x894053462d801a004402d4185a04234a415540a78bc2176405385bd04be08840c280ab0bca3ca41558f2500b627ac04c8f45043a3f140ff41858156014c053818502623e1c5504185815601440538291008e17842ec85e5044216f415589eb030a18b47a2810f151e2f265e48bcb8ef21fcc16687fe9793212c3ff40a79796029c11080ab09da130479482ab1f8e2f2478a8c14979317842ec8c50919f3ea465447f78fee2f22053c0ab179613b46a980a71f7217647508e5b0fef3db41b8c7f718ca0dc44674ea197962032628d0270b7d30be247850a982b38e41198f9a979713b47c380ab014e014c2768aa186220cea3facd3d08363f2a053c5d9014e1fd42dc8a299afa0f623fac221014e1fd42f085d90b7e105c20e81cd043a02ac3dc8f290bd617a42f283d50556048c7a290250462033c80847f798ca23823fac0a707b11f260148d5e8f7300fc5d547ab80fa0fbc0a947098f721ea2053c221014d10ee1d58a28814f0a44055833500a61c240e685d9079a35e422a84170b7201444f585e505563d1410e83ff0bd6029c05683691efa1eac03e826b04f210ea053cf93072e033c7be87f70fd21f2405388010ef60b343fa47c98f8e1db416687c894df31441d48aa08fd32f2c3f48a3c8e1302ac02885e50e1218b44eace5117551c2605580d5019e014c02885e10bb208742df8bab20c209747fc8be30e120da41a884208e131784055821d01aa014406785d90b7e2eac7c98708904f05341634809901241045274809874e0ecc52247e9874e0ecc537462b93aa30bc60a832713bd02ae11280aa830b17842ec85e520ad02ae3158ea1015618ac0c2821d1e7e2d6c1848f8320c502ae41381850c56073410e8f3f16b608842f283cd1f0e403c80c80d701562eac146833f0fc635dc136853f0ef21fa4404880301f206c42fc8ebe8fd306d42fe82fb0fd219fa7fac1b50df53a862ec8e5a904f18ac2ec8e5b030a18ac10e8f3f1f262d6c11085e10bb2209c2de81ff09963a8279fc1cd19f1209e8328291030a18ac0e682210bb20f34155894f08aa406467c80d71e8e0ffc20b80a10fef1ffc3bc81b50fee0bcc80d903a8fef1de40da82e10fee1a0c33d8679104e10cc30f811710351fde09c81370fed209e41387f50dee209237cc5ff0df23cfa750c5e5201e4054810498f8246263a63dc49503bd263e2f585e90bb217941468e39092a31ec0ff470985561794750905d07a62e147fa462d84be3a82315c62d0e1218ac1ec818503fe132c11085e5201e40ac78e828d1f5d18b60c2870903fe132c098902b1e3a3e1c31582210bca0c6c05d900f06860cfc14683d30fc60eec6bb904b131e18b45ce4faf8fc62b5a384c7091f7213b41ec830913af31ac40646fb8df6406a384c62b030a1784807894f03f60b1c2768f870bd617842f485d90bca1c242a4833f1ffa0c447198d35001a099414682428e1309b4719833e8c5708840c285e10bb20a443159067026216f42e081ff04be0ffc10e89d70e12132c7c18185129e34c40fb800b1f5d275e26585d90bc217041ff85bd04be04c47c18291044217948158f1d20b23a844eb5069845e3552833c62b20cb3ee4276830920c7271c406462b8bc21764315848f19ca31742de462b830a17842ec862b0b7a07fc12f84cb20563c741a1822120c31794750505f9db61ffa82ec2ab20b721e41e94ea185563d6c1e9462b843a07ec27684c1044206142f0900f129e40641638ea10c56403c2f2850505560a3c119846a8c571794315902184be4082315c4d5052217842ec84f10b7e0ffc6b4904b0c5640e48098edb1011412e80e88209d4313b48258ea117553c7624a8f1ca0b3203c40a881306ee1c263fe87091025415e15585bd20ab097c147416381f2058a829c7ff0e12207a80ec81f06ee206280cc1c5201e253c78d901d02fd35be0de8d6e9d4f203c40983771029362e37d8d8a8ca70a7c404462b8ca618aa55ec32d0642308a37dc6fb20312ae60368ea695672af455983a71571194e32990130efd194e8098653100d414609183d2a09f072c180504d964a29241d58b30a08b4114155504b892a12ac19f4185844a0612530c29f0ffd272e52e8a6b074e29820c2c9cb1f0e0264188833f03094126136901704cd411e136904584ee09aa821c47708e62cca5d5c49503c127ae24a821103c1272e2768130934326841d983a9175526865c183ab16f1266e4e5899513360e9c4d049cb93960ecc1d489ea939727441d589caa0830ea4593503f87960f4a81ec02b1f9528f657c8a3d07562c0a81dc7fb059a1e02812c26720430a3c1554ca7820a09aa3d5c5eb0bd23df4135826d1e7a0aac11782792021061611281fd010617842ec8185044207e4098809b0b7a170465390211f6e0ffc81589c7207640942fe88c30f56224c0b2c2cd02c940ee1ec8b18a073201c3bf82cd0ff106162ec80d308aa105c72d81fd019a02640498184a06f14046708fc6830b17842ec85bd0a9206142f283d51af732141e5437390420dcc40c49b996ee26e41968b9c97931ff440a880f102617f40e18d7a94fb29f4195899e938b2f244e289bf0652270a5e4cbc9065e0cb45e14bc997920cac5ec50358a22282a62bcc0918ae0e9c6245033879640c629d8ff4a05f11dc67b502d8a96121a6b4c1bb1ad140ae2f085d90b7a)) (q (ReplayFast.packedGroup 6 0x17b41df88ef874e2602345c42f085a236a1a4c42f085a236c1a483cd20090d2626484cd062600044ac842b11ee0d241e684490bda0efc4c08309074e25c21a4c4c9098a10bc21688ef0a46181420f43138d1625641a4831300022464191832f12d639b447f4919926e0d242888433085a415a345c95906920c4c288849b000210cc216868b20ae25ac486c311061200a41a1468b864625d2189c329128a1ab435786950d160c4c6818021121a0e9c48d897286270c8c18949159c720d9c1b6807508e302d400a434988e20d2400088fb80520c421a4c34908e223ec4aa49138a862342484c3b1123d23ee47d849b00020d0c18448fb9c1e24240008e6d086610b447d893701820c4c1c386b18d621a62238c34912b211c44998913122a0084182897b0d1124561a48933122625641d3891513060eb44c683b31249244e48980211231244e4ac8471122541967fc8304a0b3181c72d434980020c6c1948323061225aa000c00120b20d22830c607089d416682c847f0636380c482832512f1416619783230636380c47f49778d5e1a8a1a4c001069225da82bc3130d321ac41c2502b8022041280ac33500b924965e4892486930d24288848312a90d26219842d070a0d24356497b8d2a0c4c4bd4e95805e0ec44914977800211fc4a8494d84ba017a18ac00b00a90006499895900020c524a2c433085a14441c2491983fa242218ac3ad12990006000902b08da0c540108913860a1a241a4c695062624da18ac959074e40ac000890908c211b4219842f128a3a5449d893706261a6434a86a50d120d24001830483d300ac76b810480670f3467d400192b240ac0008315006623ec34586af0d12325c2308433085a0e9c0f48347070e030448489451d2a24ea18ac46d19ea23ea019c033075a240a019c6890d2a10cc21883ad202a25da000c9592056000401981e9086610c41d683b3074e244c34486950629244e681894d123225140108bc9121100060008c4d076624620f4d05712a1000605d8433086210b40f483870d5a1abc34a868b1a06000418ac315126d07a605d846d086610b448981e90609244e489905788f62552489c02101a2244a820c31d12f140f6191896aa05740ac499503b8c5a0412817c075002940ae18e8936a04f00441cd491b875a0ecc4bb8bc912354096037807506d50d1e219842f09760d1a189c43308620c4a80ec60b089d4066305871aa02b00dc18a41e99ff20e1a09dc66100d607a409d8612845714a4115434d89760d327f6cfed11860de445e5011882e1b5a6d5c4e51b550c6603f8318a00f11540ce836ca00b119423084ae90c7150c4314ffd8a6e14cc2f64ffb8ac617b429b83ca95f30e8c57c4b25874e2c927fcc6b10d1914ae296852b0bd93fae0df85fd200e0bea2d2c57d080e16927e8c0ff020202ba717c2c501e6164c2c683968c8303e409586410779193e327867d05e5064e17d81930cfe19147174fc189ce3fea289c4f306f6144a6c3c1bf1b0d2e8e5d18bb3074e2dea7dcc3c91f5306a41b64d879b0e03227cdc1170aba17f417d867f0c8a1afc3808eff1cb20eac2b94e2f837238ba6b2cd652035111e2ff81c10706111a6b9c29f1ae53e1618d8f211e1a27b2187c47f061d3df678884a89bfb37f46344f7589060c3a7b4c4a10fbd3d9e6e0828e9e870ebc54d4f3d837e091a799c52f072d3c7e23384a894df29bc608405980b200ec1b64d8d86f6363278ec19d0346026c78d8fe1020202a275fc02f06153abe26683529d4317842ea85229cdf12942538cea9c770ab46594dcb8bfa070c6e58d729bcb11ec23284aa9a5331ac18f870d0fc5347630b8f1b0851319624184ee98a31fc43bb82cd0ff930563ba880b05aa1fba3cec79d1fa1085610a87b896eb3da45ba8b7f063a2e2a265c4cb1e392f260bb903c975f13548174b9f8bf62eba547c1b9200922e62fc88b893ab161c68e498f8b063f024a1c5651ee9238614b8f42904f163478f47f78b0e3d9a13ac56b1e6504c600c894281570bbc6f240a7814e09d441387f7026202ac794904f01a208740ff8fc51fd63eba3fbc0ab014e413c13a8827026213ac27685d91cb613542f2821d0f721fdc13680270e1a3eba3fbcd5309e2152471c87f6904f17842ec848f0c8e23842de4131814e02ac13a862d209e17842ec85e5104e04c42de85c10a9239bc1ec841707aa0e745f5805b013213e410e902b131e1f8c40683731ed1209e13a80a70156176441383d891c3152c25748279afa35e42dc85e904ce009c80b46478a2e3ee22f4c5b904d909d6055805304ea17a409883108bd309d409885e9044a3e1c19d45e9814e413c5308225043a02ac02880d101aa033c19c8275014e014c82781ff2056132c2858ccb0bd234c40f88ff88bd307fc64d85d90bc217041ff85e9151e414c7dd8edb11c2191c7dd85111db62e5471d8b8a8c8f40745cf45e98bd617a40d6810f008e2f2213ac0ab00a613ac2768f8706220cec2f280ab04ea01442ec85b91afa275405383d31e66152402980d1019e03540fd864704ca384c7be46478bc23cf47fc8827048509d627580a709da3e1c1368e330676178405580d5019e014c02880a704ce17642df826d01ea3cf411489eb07fe413c02385e5020a10747c283d3021e3ccc3f1905f0fd609d440381bb0c8d2a867578304814f) (ReplayFast.packedGroup 6 0xbe20b4c29902d1235616d82b688570cec47d8342861b10ac186868a916b120423e8522861b0c340ce8001193e0f34189830d033a327c1e6842b015a239c45a88d5063a017447f48d580ba23f245ac32b064a25aa3a7c8b5120a25c2215c30d03560674000842b11aa14ac3a78c9f1b120f3422a84170a9a11f41b3800106260f843518879118e22147d187a88e9f235418688f706ce0d3c2b3856b035610ac000852b122211ac000853f0ba2062c0ca85cb085a121423e833f008e1d3c4444911800210b4189846b08fa1a8c46148f7835606a421585ed07960fb41b348d58bca0c340d483cb000214bc1e4836509fa1404282819d034614fc2e8818b032a172c46a8d89079a27547db88f70d461ea446380f91f4a3d94451829119cd2356216881e861b10b4186881e916b0ca419788fc8e9f0a5c79a430d861a244446a83cd1b1222d41b642b788260adc3a748b580020c4c29f85d1031606542e588b5118e1ea407c8fa51eca228c14b86d7039e2e1444249118002235418683cd0626362429f85d1031606542e5901106da22d47978f8b0f5123de242846a91ab0c34217842d11ee000418988d511cd243e23e854c91cf10bc46048d586da22d600084fd1f6e1a8e487832920790e4e0b68104861b0004186836d072614bc3de43938bca3d321a3c39312d90c4e2428308861b0db4000842d0f7a0c4c242847d061a0f8422788d50676230a189c0010f7a14bc71c430d8002121423e830d12da0e4c189834712750e4e194898686271a8c357894512a10c360008481131100064ac8001061a0c4c1c988e7193e067448888b506d124461c9830d11ce0c4c22784171221239e1c988e70c0e24464ac84331225239e18688e7121317642eb8fb891df06440c5843111561ecc16d8d971be61d3a473c39306260c340008959086610c4484854311de113c64f8417033a239c45a836a91df25642a183930862181c46c48b591de22d2484c39306260c344ac84310bb2113c20b834887270e4c47648ef862200bc484898507c2247c1d5897c8297052c00a48ed885a10cc41448b592da0e9c1d6897d07c226121c9c313061a000445a88f1072638e41b3836d069e06a459f48d592da0c744ba48b5886210b446a830d0f7b0f141e181a90bca0db232dc1c519f1191e14b865a85ef37cc17b4313885e10c4469830d0d160c4c4ac8cfb086610bc323819b033a07241e485e506da22d43de80f91245191e64f85d70bb2181c1e48fa90c8d15de282836c895310bc465430d885a0c3425485768f8306a41e5430d861a1f04476836706d217840d183fc91db1f0418683670f8212a400088f1072638e2474c36706d2178471147c1886610b425488cc8aef10bc41844a989520c4c4ac842f086223a42a188ed1af2181c3e080f90aee0a4414f88b7039e339a474c4a9061a256421883490c0e2452323c433085e23a2254c3cd061a00044ac89110c0e191c25488ef122b105c7f489d491df10cc21783671195191e1e68001061224441898959085e23bc4b8841720822302254c433085e3e0c32384fd1dea12a4465491192b2242e2a188229207150c46f458f8a86231a2c5c58b0b1e11aa47ac4fd06d50c36186893311ea0f34000830912b2247436b831314c215da47ac30d0626256447a898b12060eb44b84903861a0c4c47a898b0002256474a831091eb0004745800112660c344ac890b122a25a4219842d119a10bc46d835112660c34000895908560e541f783931c7224741d6836d124223d4488819d015a34047058902922b10cc21688cd085e236c4b483950726245448e83ad005624824b4c3a7075a25fa485c959061a25bc2168433119a10bc46d89690b42238c2c385c30b7e17640fe890b02c21edc639836c926710c421688d507aa0c3436b831312b210c4455829f0aee0ec448e83331315248e14f8576923b0ecc1d8896e8aef17440c581950b9615da487c979063a25c2480c0ad06d923be4c583ad076225c46688922861b0c34217843111e223bc46948f1886210b446a48ef861a256420b84310693150c46c430d862600041a488ef12020d4c1ac800b00f2243c186897111e20db421585d90bc213f47be490f885e10b447b490191de0d24487890100fa0d6248cc5e50795243e477842f085a112c46d490191de0d241a98901035617ac1b6490192020f041a4842b035a01e478a490191de25641d3842f085a25cc46d831d079a2302479c4fd1f0523be1a4831312b20f841f3893312f624041e6844911e623ba482c32b120923ce0008959085624644798f7d09fa17b2479c3a711e524064bd835112b20004189834912660f9c1f083b3074e24744c089010056260a480c91911e610ac68a890f12323e9c4808339126d240621689831186009c19589009f4f10b43b48d0111860ce4480498d86360f624bdc4a912b125560058fa692672564254893312b2000418983e112f60d244aa4983923235ea4bdcd771d1626041d5892292ab0c4c000897112320f2c0d48f8706d924de80783ca92670d24000895909520f8438f81a9124b0f2c2b1c5631237159c23549198922158c235434992b20d241a784a9886610b4466841712250d2626484cd08ca0004217842d069212a418488f7879a236a474c54311d112a6286831300022564215868b079a112425488f712e2)))) (q (q (ReplayFast.packedGroup 6 0x11624b4c52f073925668218b0108de2bfa4a8c56b0551245e3048916928b0084182493b87c21092499cef904c9248e04a8954924316e4473491f8b3e3f9200bc30b002e0c2248ec1c11ec124562b58f5a8f4f0f848184433899a0f9c1ac43619ffa0e721a6cef3044d021605281b505c210cc80d8d810d063dec0424157814a10cc33f86830c8a18f40cb812902ae030a042c6810de61a0c355863d0c0206fc28984f3014a11bc1b080c70976021426f8c8706990a4e14986fa83ab0754659454f88c2153a3cbce8d02f11e163c2879f0f4e1e5a489cea50485244621c8dd2920b14d4121490388c613ba2aac37b1b150ad609b82b48313083c0f040cb9c7a0b142c68554818b03140c480ca8c970b9408a864a91ff068416248fd814a363247bc565051a0a3c11982ac91e316347c048ef8b12342a2ffc45f1acd145627a85ff088e0e0c28a48ed94d20ea45c048d59342272a45bc29d0fad22962a18f6e910340c443c4831866a380a416c25d055904b609681bb1ad908ae06f822a8f632d6c8004795898a0d620c2c1bb1f35025e8188e6b04cd021e0e48c9f0bae061404383c901361e52043c08701363c140e48c9f0bae025c0c285dd19f610d40b687b102460aac3f18a208f630f1c0d680e701511c36194870c8d4711dc239847918b5021e04381550f6211b435181c9193e175c0c28e611af213bc2348f4c810f072464f85d7030a025c04380611e25021e0aa80870f6120a625088208f6302ec21e8b19165a022c31886370d5e1a4c3d8838b0a222cac19b8afb0f67008468147b19cc20c6c7018afb065212c45954087812e02ec0aa8d5f15f62c6401080870c6e1a4c182831d16111dee23d858f09dd1c3670f808a863f0084832838a830b1a8c73081851af233ec04b809b00a22984386846315ae0e5c6f582ad1e36098c18f470d885612ac23383970a9a0c7a2edc31903fd0c7e597831f1645163e232846109550d265e78bd506be2f420c2cf051c06025c0e48c9f0bae33ec73086a31af210d40c28ec5096218b402d8eb1073202a401e85db1c961ec43868d2904da1f8c4318bb2830b380c04b81c9193e17742eb8cfb1cc21a8c6bc8435019e3e5425881850692315461a8c0718420c742c741858aa23ac4530818515ad0d2662b83490b1e150c25088388693302c61b83291d590c7e1a4838f1205025e10e81c9193e175c04b8027063e1e541e4431f9cc2072402984b10052327c2ea85d719f61a8c6bc87b30ef61f8c18f880c8f67014c0068399004e00a404b82ad05563e2478d81a10f62368413b845f08ce153413547b1855a12c481087b11146231c44982cf15d11ec65298bee8ef7009c0148053012e00243bd81e1051a1e560d081788ef712c422f84670a9a29845d9831f0b1d1d3e11882868e0f37ac0bc46f18c6e1bc467f46c385d60bb412e823a8d6b2a6460483a91891184e0338612862b003c18a468b870620a22e8c4831cf9173e016809e8b97071c0be45c98392115a2e3c44719b6406a283c147039210640be44a98d861ad2226c2230ffd0c362e485c7071e0ef41ef81958d8a1af20c8c2ef0a0e17b20c5c1c5013605fa000c43300020c342544001832211341868001031635e46c481470a5a17541fd854d08c233a4640418b8322113436b830d000214fc2e88433031606542e587b10d1622a20c8c44d08660c3420c877b089a105c2e781908d170a7c7c545cf91fa11320c8c30d000214fc2e784330322062c2e5868a8d471064782468b91522354468414f882e041a0a5c14f0295169e012902e889b0c34476442d8c0a1532186c42d061a207a1a3c7c107a50c361a38001061a175445b868b0c0e183c224844d0b4e0f342a6847d090a14fc2e8818b0b961a8c4518f2f0f29169e2d387b3028e3c1c6f3817c8b4f10c447b4347861a181c45b8001086223bc2a6848508fa0d1c19d88be85e7169c179468b861a1a2c3078707052217642eb842f123a220465990310f811c1e217842d106210c4217882d061a183c30388b7000214fc2e8842f031606542e588ef079a15cc2a68707090a11f434288f1114a3cd4023874e91e3062c2e582fa91df242418648eb839a1142440c29f052e220245bc30d11d6183c47788ff086210bc45b891d120923ae47780010a5e0c342ec85d7085e10c421687c111d523be18685d50bb2000429788ef07f2068c1b648ef91fe23c418680010b6a183c47f8419086223bc46c48ff861a000429785d90bae1f063e0836c868f0004242847d068d239e24084ee861b0c3447388ff1af21ecc18688e711fe000429f89110bc2245422a86d70332247c1fc852f1c72121423e8912923f17440c581950b9624747c5491591ce23fc186842f0862105c469491191fe239c186842f08622444148891f082e343c48a491fa00e239a48ec42f0862245614f88b692271b5c0008481205a06542e5843110ce3b94455491191fe239c186842f0862244480888d2922323fc473830d085e10c448288b7082e401a482c5d10b96000429f85730e0e1a140c582fa8d970a5436548ff91ce0c34217843111fe362446948ff861a1ecc473830d086223dc47ec0010a7e17440c581950b9603e47b282911a1d23ee1508d0e91ef22ac7d288d88f6710c43d9452d8a5a14bc78348e7861a23c238ac1510b260b1217cc7150d0a) (q (ReplayFast.packedGroup 6 0xc941958bc097cf2dac5f3856f17d1410e24c8ceaa083181481ece6f0b792f4624b8bd0a06f0f0466d8420a05f078c6f58c83035940860d1901b833a05f2803c17502de06b2669c9f519a6107a7ffd0450559023e193808e8d631ac41c44ffd8a861daa5e6c125035908e611c846a93872f344e1832117853fee2d9852a9ff323dc1554f0388e63c0a4abc47312ae2512765c03509163b2a7f6c25715e11b8e239835f0dc60c127f4cdeb03593f9606980cd03591c8e07c80fb0e453f8603e81ac87f3052c1fc4fd98b160fd22d1c5a30b42310a7e4c4af055a0aac24890549f7332d434c4fb78a6a08fa7d9c4cd06b50fc61f881a69f572c7c58d85a315cd3ea62c583fa857f0afc0fb4fa7895e401472582eb03ed05360a68cc89f3711ec73e4f95823603ca791c0a901ad1a163428f2299e31efc818425184a228ea02cc90100b12f3e1178bce953f02bc10c4a93808601040d64a7f834633c463a850106d929ee009810894ef29ec53f8a93075a29da53fc3a1074629fa53dca7b153d3e3e2c485be9f17100c76d4f8980f606b27c1c1c714a93e061ab8355099a0fe278fc1ad1bd6040a703cf1f0a9910d621a8e069dcb10d47724dd3886a374a4bac43512e9130621a84c087db10d41f64361886a0d824c5c435131537fe21a8dfe920b10d44824191886a0642700c4351c013df621a8ffa9e0310d47804f7b886a3df27b8c4351f653c4621a8ffc8a5710d42954d5b886a356a081c4350205273e21a89ce9c9710d47884d15886a34524fac43513e914d621a85349c1710d472540eb886a03aa704c4351c15374621a8e08815710d40554d5d886a3742652c4351949085e21a82168deb10d437a4d35886a34d22e2c4350b89335e21a8cd698c710d463145ed886a17b20d6c4350359193e07c8f8e85ef06d416682f71ab903f60da82d70c9e03f234ec0250d393dbe698854c8a67119c2998da1051d0d2e22d834a9ecb144465e4a9d844a2a727b0c20903fd3d6e23184aa9ea335241474949844612c221cc4670aa510d621a843907a625227a4c2990ff912b624984ac8f5f147462e47118e221eba79ac3d306793cb610f81de92e70a7c4b94f279dfe236c20388e29e33100446e4eff881a100446f47b58806102e47188db08161eda201ceff0f76100c3da4eff880a104446f4dcf881e10043da4c57814a373a389c4171af91c467e487a0831b1c4c33c87110d7e0632343c2cf0d0d2f3e1508bcf1f560a2c2ea8c569dcb00947034ead8f7e090a74ec62f1a3d1a6e08a81170d3535d60a885931ae9374e705817a9ae73e241178c831ba52b0674e8359099a1702342c6d90d0a35ca128caf104a22b0243fcfc103e621fc2354ea5813a02546424e9586f63cb2745c21f1d5139862498e23808a0052694c5870b791a6e34d8038823334a408c4bf98a6e0f8c1cf484b822e212a350cbf91365171e48a82aa834f06940d345ab836e16aa246c4770d4108b6013822c85e30bc424641c38386171a54eca9d1fd9180e3018ffe92c701d42e7474f82361d3a361c0e50d8500060008962928300044a04e1f85ca3c9a2d5c5f50b5537ce81b890082d306ec0b44de99e323d224a9c52f12a519ce17286729bcf05047f040fd836a03f26e9c5df051d36f623b84d69b2f106c0c54d8d84460aaa55ccf23052e32e436846a58d4a2ae26c5c0211a3d360606b82268d3f071c34f4d6d922a0f4a0dfc1bf2035359e48a83d49acb06a410c4529837e14a2694c1950ded345e2bf8dbc9a0f140c10c4d018bfa361a67ec2a11de52f3e2ef85d7179e0b1265cc55f022a19143388701025623842b980f51cad09c600e82711bd200e2656c4f3198d2a6e0bb80751b49294e1d783a917491c2e5298a9b0e150bd62fb8cad05e929b616c87ba944b12f400e8cb882bb28945eb815d14d9336e1fe83f70b0e10a2663c601198d321e23d84ee98b7253c0bc45618376359477f41198ac204620e5c1cb19cd315e0cd8ce6989717842df445d85c204e422e429b8a8a0a6c7f543bd8b12181c20e8e3d039205142df866d02f906361c783bd031a34323d6c55f0f5931262c48b40852b157c14a85728f5b0a5c3d649cb8afe070c4e546478332175422a45d38aba174c37b44a18bf212843234c458376406a0b1c5fd053e058a08cc38f02312cfe1bb8b3e9843070467e4663845e09922aac60d1de514a6279855481bf14a406f45a98afa17dc2d441a7834e17b2116c2630211037e06f82b1045a198c68b46a1863a0d7c4a286a112691e7e0a282c08f0b3db418e8329184112363c2879e8073123401c4a9b95360ea46254c098bbe16f25f7c1c1018d2f4613f81e2979f06646734ba78382404a5c2c1c706012cfe2799012959308bc1334a998342066c0be4a69988a30141d38c5294cf13f41b34983828203fc0be48539306207a3c2c2db0f091e7e3c2879f10a528de20987b693970b3c68349a19342293c1278a369343093412c8ac887db17b41f68360931716dc2d885ec93133fe41c4498794ce2dfc1d48ba6930b3d443bb49838ef23d444114981845e0ab24bfc14d1fb125f65fa8c3707662a124bdca8b075230c2260c4c1098617b24bcc40d104525d67d98f7092e70a743e946cf85ba1b3a467c56b119d25c613182ac92df05dc782482b90560de441a496d81fe09aa4b5c68d196a) (ReplayFast.packedGroup 6 0x303626483588a9f24842dc854e93933cac4e48c0ca2230ba401f8bd11b421ee476390c38c12430a266cf930a55132626484cca21f2034410837d103d443671c8900a2170f841cc437386e62032753c81910420dec39a437186e23a9a884c86510da0ddc4355107838a2952882c24f1585440e2a788e689c306442708216a2030da41b38e45033a06a46c84c89991243fe4368749070621aa763c45f1d8d31666158c3707562a124e4cf2b13920ebc62c50fd86da326a83ac2ed20e928c65eb8a3102b62a1a87dc0a7200143e62738bc121e943de7e5887897e72fcc1d18bfca1eb029c4c550f3886617b210acbd1042a17b2878c41b030143be3f987ff059e208a3d3c3d319661e9c43c50ed9e523ac46d64f5b911a243a715ce2b1d513a5618c87151d5138ae38a8e2a911b119c7ad483985b62232415c3ad165d1e060cf81788e6f1e0441c88350b561fea345c73710561cdc74a868aa1d738e41b650e98bc20db2873c8210e6a0e0c40f4aa180422a82872c22f0eb9303660883b11819438e11782c5212b177c4c04daf8bfa36ba749cbc11b59240e23489029a73003469c4349982a0d2484a4db79a8e438a602c2770a6a3012644cdb7022e219a363c6c719123a4a871c315004e01546d6882d1e491b8e0cd817886470c8c371464f8362193a7b2c46f1ec936be14f8dae831b101c0c6445d836a1172717c5f11c5d0a4e0dd82928c8306c4320453b863a12fa299c53b0a650a562fe8294a14f14c475642378b1a08da7c7c6091f1d1c4e30387129b0b0dec6c2506d8a72429a7d0c3e108c20d640098463073934d60e98d3482af06e40ab408586f6021215bc1b1056d1176217845c9c5f0a5c7d040cb828a032a149c4f5052505260a48e2e8c83045c320470d88e61c32394c7550e5222ba78bcf17103d36ae0ba816f1dc930162748dab09f212625d0c543116508e60a4823894f3301460583b114f12a9e55d8aa71631297e5308b868f872ddc52f83b317411e9679290a28f1b1f0c3d282d905b61e326a6cc8305151ede3db8dcf1db63532601c3a520da300a870ca6110a5437e1a9835508ca003c0f04985937e261286ec29f100d3d267a487d48f4b216416e87a48f871f0c45d82d710ed436e69983fca1b32f04146423984720b1a86bc0ed035908de11b82c2970f2dec5c38a2117622e642468b909f9f1ddc40b82db0ff93f363eb82d9104530567e78c1505b63f327e7c7831f9e1dd23dbc8af11c63e443db50d59f22238a179c5f705e541ae2e18d29084108e60f98239058922561668894a05f13e48174c0f80f607da600cc0f20d6300453b42f185e23052869cc850089434607583609a3b34746a54d4d91661e8c2fa8d4c922324442f645ab85aa16aa867c4ff18f5433654981e0a197129c2354f53828e3d4a864c3e3083d431e2958df6a18b162484250c38b0e17b2860cea10b8142fe818853307393fa60e280cf00a2014c7f450bd81fe040400a50bb8646276a7a9c1a5034e05147a9470d80421c3230ec4b50c3940ee013903aa173074c0ef8d358d2e34d285bc01106c142d619389aca167073406b50b182fe06040138deaa15f2f044c050ad82960fda50cc1a10102320a50bca190456285a855c10101fe3c8a854cd430e15429e15e80ed0485429616381491f6e0b0a0eac1d507a5428e1768c83002a06b4076828ea143090c132509f84d629541214ca598c604125e6cca51799373e207840d0f05236e6e788db08121eda84ec81f2137103c3bc50998bfa059284bc80b105f20bc7b6c29f03092fb6295854c8f0b3db43c28bed0646301a2b3c56709314256400884b1049424e41187ff103617c46d7485390a61ffa727c7e71c9e207a6ddc2eb035926e630285230bc236ea251c48b0946241a4dbc9b9136e0cbc1958b7e93773214016833e9297175c4a549b7936e0ca44dd4981851a2604147509184fa0aaa647cc631ef12ab664182aa9553117c233854c86b701f40a5835a93570cbc4d549b386460c944d949899312340a553caad161212fc5884977954e0d7c55446b19dc20d7c35844bf897e01b41af8c8f1dc124d64358edb10ad149e2938b2089ef1ffc40f881909ee1f2a1c4c35f126a25dc1c4508f8ffa372c409502380f60052301d0230c0542362108d290851422e15d8266a113207c34287fea10f01146f550858c0a16f2841c52b0a6a09aa840c53904cd36de6db886a8ebb2f0414543d788aa0f5a367c6cf0eb941fe5e0828ea05f134c2354f599c96339266bc7f90afe20da5d7c493152640ba23cc479175e2cda48dc2eb0bda335c48d42c98b260b227a9c4c10b2937a66f48f531eb22c2a83ec49908d538d62958e34a0f73c441cd50799526077283bc1c502f51b2e2af86caa0eb2f042f649858ffa205c4c28812a0e734d40f1507184fe17b2837c1d1055609f40d6506d875e29da835ca770766303a079c0f30029419e261891b8b1a11aa488c91112351046208878a8d9f1b3c3a3475f88c60e5a394c37911511b3e39486cf0ebd3e5e2c58f9694670ea41d98a3293fb3c444fdc0eb073527de4fb89fd074e27ea832d065075e0ec45c1506596fa0ecc5dc5057875a299282ac3b3076230125e0c5690aca11aa517c14b07f5133626685ec945b28bc1d38a2c938714d463e49c18a7216524dfc9c31782270418e89be9783))) (q (q (ReplayFast.packedGroup 6 0xf941c3442d80ba08948188387896220a44858a6e8693205c3fe82cf0fe10a0640b82db0eed052644882d31175030e0a4822501860aac156825f050207ec1a48387066e00a44a58f2500a90e1e0fd81f90676129425385210a3614ac69f8808869307ec156825f0556087c1128315021a252c7508f2506920f4c3058523042a3f1447f828e869321e448a852f1b4234d422f842c8503030c0a482ad04be0aac1128315045a07fc0128eef00aa2ab479288f70bae177c4a58ab30b82243a116c48109d6146428f8bec8293030c1c382ab055a212c06780d101aa0144116825f00a60a44023821d12fe24544e58a090292396c82c85d70baa14ec1628fc7069105261c380cf01aa014c15580c3055a097c425821d00a225fc5048fc712e2034411689cb122a07ec023833506720a0440784610c5e0054641814903ed18be0f888d716662c4c5088b0b15fe123458e4281870e034406182ab055a212c06780d500a6097c028897f052208b44e589150a92029c3038d7d0b5e17b42b4828110fe06b45e5862e901f24544a9854d101e1332504ce2b00fe24042f287a4939708740fd8053019e03446b6866b0676223423e90eb1c5620224bfc0d5019e09fc848853b0359212e1c380d103fe0e1c15582ad0186120487d83ef1d890e1e06183151a72089c72282ab055a097c425838712fe07ec105820913960cdc0148485119a2ab447b49cb993620224bfc3151a72089c156825f10960aac0ff848111ce0cec0148055155a02bc01f8f6691cf1ebc6a48f871aca3972425c2ab004a3bbc0fc8aad10950e1e19a80c3044e25c47228d39070e0f3447c8ea715ee22a658b83a91485203e2248d2e8a6714cc234854911cd14ce2408d210a9a0fbe2739120870f0ab412f82ab070e08246b64387855a097c4b882ab03fe0f4c2b5891503b2408a061c0c3055906be78b87ff1b96207a061c387052228241558e291e9e15ac0918879021a0cd4516897f1d42121c6db8d39062a011c10f8f57168214cc1ce84f90a4617bc4078083004a3bbc0fc8055093239248178ab307de027c0be81af11520bec341863d0186372c06287668187030c3b3876b13961d42407c21f147a011c1b388a90f6e06040ff83ff03ca203a4bfc2ab1c52043419a84870ad636dc43c8f4f1a72089c4bf8af30c22402c0ff904704162332579c1230ad62bcc147821103b23002579c56b04ee08cc6908c02945b0aac1c38a091c5204345168af285e7150c1794af385560e1c5048f4f12ed2b961d98b208187030c0518f629567009418a8dab013d2ac6291871b1f6928f60ff826b045e3a2a454c755115e3b44454480f8376203a516c51f0a320aac27284e9178236dc509cc0504d520264048b1894130a44503c7ff13ff061440d497f9dde25fa4d0cd4304d525fe1138d39062a00940fc8c83015e23dc690821892ef089c722908e919b348410c81ef178241f245ccfc11a421262425c0af1ecd202657d8b11165a2c242468a0e8dfb13ac7fb85228db7202451e46b19a761936013817302da10d2318c97f002918be29d814b0ab218bc3d188ab115a1934447462f808e212c40d4387870e0ab229dc1a1051e08246658da0870f233429d805300a2035406780d10522268400a807b035a1bf4383825d0556048c13e807f008e0e1c31780871af20ce484985270db518be1e98b18870f0344029805101aa1c1c07a8155019e0da411280bb0636011c45c843d010e0cd419c89590d62022c31786310c6e1a543578693070e25144bb8af31dc22bd2358ca1313fe281c3588a088a4f149c56146db95562c745908b0f163e122c237859f0db51bf606a80cf119a014c02886fc919b034429d81fe8d672acc4048af715e612fc57a453b83f6014c02880d5019e034429d870718c600547098e331bd63fa40aa80bb06360204466833b1c22091412e82ab04de048c13e83d3221610f46408a3f06ba1acc1c38a2795ee285e58b83a716411ace35686b30d2a19a431b808b142e38fc5168a26919b1314112847b190e365c0848a3f21f6240229dc1fb0a751bf615582ad119a2684653453b80a6014406a80cf05560ab44d080150a76048c43c90f70dfa40c4135453b80a6014406780d5055a268400a82ab020a09ac823827904f608bc6a181ad00fa14ec87a84ed062229da29dc2250ef614ec19d8483085514ee19a8c1515ce2b8c5588ae1154a14ec57248b99172448a5a7cc2d169e309406f8b6294db29b442b878b05b621ba116c0530e0e318c1164a13942628424d0cc631b5e09aa128c9a104a129b653688b305ba1e8a536c2d714d92d767a98178942740d4509422b96ba08ac5e2512597962ba246bcbcb15de235c2888ae6a01708cc8055123825a3eea890c5b30b5a41d2847c68b2111408e823902320163f02811c8e71303184426048cd84f236bc81181ac908708bc47f89808dc70684371480f85f63b6c33d86670ece210c62b88cc86ef204c40a880f06ee423a280c3691202140477b511f82960ff23e8c2970fa1447644083d2a1af00546d7c0e921ad235e4588daf11ad446e2b38cea9807159c600c3610b1617b253bcc0114ee0ec460151198c0e154288bc29d0fa944562648352a2271f4c6e587dc99633c542348cb09ed30fc48684dbb93163b1a076c0ed01d236ec11e4f2b9ed21f52414c8291019) (ReplayFast.packedGroup 6 0x31dc46d868b16351eb639e87e70f5a208a5f9cb1b142e2fca681c33f07b133c62ef85e51221328e12e8c0714ed31ee0ef907918f6125c0d081a31ed20f2a55dc4d50442086c55d87b89623017c53b4abb84360bfc17e82e903f607f458882a907a62aec5d3c91510f22b1e5639030964706046918e80962315145974ac78f7e1c3a55dc27710f20944073805f021205fc0a38c7300122eac8684a518d662b824d1c1df20f241b469a47b9a1fe1f7c3ee872d0f8a1eae27a8ba68f4b03bc3d546b3875a0e8459343e7936a093c4d140c387ce030c02c82fd05fe115475d85b912051ac6437878b05aa213a06fcb2315762c4406f8ac687cf01640618cfb00b2086c17480c30dae0f9c6d087b9007e2f446dd43e78186016435888fb0fae030c5ff83cd00b2088435888fb1dbe0c5469c831b05fe07ec128827b1a860f9c3598a5087cf1b5c174879507ce40443d285ec8d63016411082e901861b5c15486b103f609ac60386da991300845054b2ba20a2c8229dc5df0bca179c48840ed81da08fa061cbff0a76030c15080588187016429d81fb0442086c69c80c319e207ec29d821b044234e40618edf008e0a4465184811e1e24545958c88994707ec29d821b044234e40618ca321fe2c62651c1fb0436088469c80c31dbe38a454240c387a6030c43c81230ad644443df8ca299e3368c19d4bff9a560162415c82b18160e8c5ff4c0799e239fa542d0a904a114ee29d80588fd72fd454283a918551cf639e87eb106e06e4717453b8442011c29d4b5f8a0a159a55ecabd15cd2cae4ec8ae8957b2c8412c8a4294e7074c34b817502de2a4c52cc17502de25d226dcc0709b5186e30d8abd17e20c9c6084a338b160ff2515c605218127de4bc881e887727dc519843b145528de39a825786fe207a125cdcf146e238a124c24904ae092c52c424994e609245af49cb9aba2cac4e54cb799d616f2365c7fd0fca205c3658776994f103c76d4c87942e2dda628c0771f11272e6ae89ca967b03947804a07801a41ea4ffc7ff101a0f344ff46ff8446298459e86ff16120f341118a06967b2cf44064997877e0fb218ec31d132d2efe1cd88d48b433cec5df85a1176d267638a841e8e830c744ed4733a1021f42398c99d076627ba343c73d0e661d0434387308b571cf439087410b561cc2623c1771b4929768328a5d20ae29aa37fc6ff07b22c22603ccb7060930167e687fe8dff1bfc19f46fd8c0a1bf2601cbc11fc52f7e0d48a18975316ac3e74a579c8e1efc757491b84ea0f4a429c24f04b2295a24cc5df09311bfe28e822316120f4c13a87e31752214c111851d16120f4c13a87e3094e1294290851b093608940fc8ea50dfe2f7c7be846b12361bd473785c10ab22d041ff853f1a9e1cf479e880692373df413a8b33123608f4600cc690fad2f7e11281ab12c22bd638f8f1692372ccc7be87d090a7088c58483d304ea1f8c48d8853094e129428e822316120f4c13a87e315e9214e111851d0a42146c0418023218e40f4429491b8a3a088c58483d304ea1f8c48d8ba9894e129457ac5210a36088c11281ff15ea0d9c0d7491b894e1474290851b044a020c0fc8ed71ef209b4011826517da429c737901e8dff246c2ef8e468ae31bfc2b848ed91da2ea225fcacf155e2b4c55184bf15a1136623b84d91a051f360d1804485031ff43bb88131a820a047a38c508883110431d8bef1be2028c3e64bc5813a02546d64bbb9ee2027a5b1cceb16812cce295890e965b2fa45e383a717bd2cae0f9846a8fa3099c760826c853b0a743e84b1381fe1712448ce2911212c2e05186729613088c57fca6115ad2bd669f8e8b06323aac29a871495e734d48664ab38c16367a407c80f15ad2a5e306871a94df3da40d64a3d86da02d46ce4a2d9c9611aa508c509016f02dc10c4a09853e1cca4e5cdc508d5272618081991a4925fe00781531525254e004902a91ff11cc23b8bba91af36bc12148bb805e0c3a448c4dd07910f165498d9c878732a41e183c5092e1372425c4f52025203e5748255165d20266d782408f6f0d9c1b485e51c611e960fd90010f7e4032317ce3906cd14ee8738e4e87df1e0c3bf87ad0ee10e1e6b1818086ef21441678876842b3f7466482c08187048c85f887880b30164043c2ed0555016602c80c31cea0ab402c825f0556030c02e821d01a23ca41c3808703fe0ddc2328569155207dc79286071e8a162410a437780ba03446d0891507aa396c2ec88091202326a043c05d09020ddc043438780b225c415580c300ba0894258862d07b238a447c8829180e2a5c1d48c4686ef029c1f7408780ba08947624059855a0aac061805d01aa033c7948291010e009c12e8ec90f4a24542eb85e500b23ca4013805d044a12c410e80d120760f546b98cdd06ee0e1c3c2437780ba08941bb4087855a09ac15682ab01860a4413d8279010d10b64618edb1145021e7ab805d043a0344794808700520e1e6a98f7508c23762043c05d1eae0894258821d01a23ca404381ff1f8a07dc26788290bda0e1c216844916550e1e1ec8b2a810f017406780d5035a3d5c3168f29070e14ec475808702a60f94385453b80ba089429d90f5085914ee02e80d1008e34743db438780ba0f641c3860721ea35f21c3c05d044a0e1c216c4b1105227221c3c05d019e03540d68225085a)) (q (ReplayFast.packedGroup 6 0x85c3d880c303fa017c42f88630d9e27bc51a80c1186d217e12d88cf0e96088410b87b11c520bfc1ff84ed09ce16c483a84f1150a1d1e4308f2b0e8e34dc42f427d84fa30da3d8c2170f62268e10d82ac92ff05cc0b681ac8f63233c1ea88cf042e096c06181230ad6268c225844912fe271420c89030f6234f41e547b1920615ac17684c103fa05e45ae81a318ea0da43d849c58962271c43188170faa1ddc16e8af092ff15ac176825b134611242258123042e07ec2d8841d082e262c1e582ed0f3e2b1c48a8af3175603bc4bf49a3919e0f623a5c21705591d163a281850e95239e0058a7a919f0bb412d871d08f6379462e8f87178236ea415cba707a5085e10b80c3102312c48314717947e1c5c6408954842f085c174825b0e3a11ec62e8f87092236ea38ec0c3067d1b6e3bd83448d970bb427690f88a7b071478e80d685eb3a9c4734281859e0bd213ecc5513de302c51a80c10e19085e36d84b104fa085c12d80c305560a0429e8a711eae31ac1a4453d852227146358811030a1ff2140c2ed096213b427385b10b6e2f0483a90f5044e064469088cf201608cc29e8c6b14960f9420d8417050109f612d86db03a61a5c38e821701860aac823827f04fa20ac36589c71f9e2ba2365c1730d9520ae0e9869721ea262c10882268d9705b452881ac842f1b6c12d80c303f607f44d1821714d209ac36582ab07b20f5413c827b190240ca365ca6904d600c425889c70d9609e413d83d907aa112c224882b079640c476382ab07aa0bb4118827904f621e42608f7707ca0f8c0d685ed015e2d6a10bc9a30db6096c06182171432411210bc4b1042e411c4e386ca842f0aac1ec83d512a6048c2b5844b089221e4763842703c20f941f1821693471b6c12d89a3083a0f62534c25d13c7359c15549c584ba171a36dc6db01860cf2473c7790ffe3fd441046db8186096c4738a1904d627141559047046608c44f18d430db5278e0fe80c3006207ec1e68d1d044e2a7c4f1833e943307ec0fe817302da040415582ed14a206b4091827d14320f4c640882b147d294678e8fd1044d2716473825b083610741e989c504d6447415549c589da139c2db85b104ba05cc0b680ff02020aac1769075024624540d684951ac1239e4d180c303f607f415588e7006209ac823823104f20cfc23d8f9b18ba3e1c54f8227129e02a40408e6091cf0aac06181fb04ba2714113833f08f6239a4e2c0c303fa0cfc23d8c5d1a92403c72e49a384b613b427385b10b6e268c4e2822693ab392c62e49c5855641d45e082111a4208cc80588f70a7a24544aa81a107a6292c78a89d49347029c4a6d075055523766198c37075a2fd2453c4ed19d616fa29cc5391c8d228627688a0857b06b415e8808914316fc2f09042905b232c46e837b0ec90e662f0911a84b7096c1cc8f050732096c416847b1bca35e4277482d84b61b5c41646b3929a1acc450482d83fa0e640c0882d03fa0e640c0825b039205fc63980c303920ab415581011bd60cfc1ea891503ae3602415cf3f1422089a39eca9f044d191e50180c115cd102e7888d328733096c36b825b018607ec1cc840b1056191c563873c8c8f328c1178646905720ac5638b10905709746518231045e08cc53b839b079a12c460a89c50eee1eb607c8a3a8817102c15646478c8e30545e34647982a2f92205c39903f6102c3d6882b0c8e2f1a3d6ca6917ca191e3cf8c1488170e6412d81fb08161eb432348a195f22c0a323c26b1142229c161864705811eb60fd87bf08160e6412d87ad114f305452847ad84d6030c3d681fb0f7e030c1e684b11345225644a88a6934730544e2880c8817102c1358399114225365988b2515f922864818d3c88170e64205487397823d423d6c3d51a66223419f440b83f61efc60a8aea8733096c30385bf0b0e0e64818894d14ed0e6612d86070b7e13b467581fb07320aaa1f7c36f044d0e666888d7d044d0dde200840d10e5096e12d87ac85e70864113414986ee052416c82cb1141096e4d182f304b6097453c83ad1e85096e135839907de0bcc4d182ab1c52096c206909684b70fbc0fd82f31346096c5e38dcf08150e6617989a3178e0fbc1cc8d2a978f2fa41d68bc6873309ac07f810103fa31dc27384ed05e60fbc1558bc1051e34bc7e08ceb0a7a38a41cc87f7028e062c11381d7002a0d4469fc68b163134be0ed81d91bd6062c1134d2b83f6355484d903899af08bc155437786ee216212dc4d504b5268e1798b288f3f1efc818879e92f321ac207878a8f3f0b0c16085371e6d0bce3cf82f307de07f46398c770302139c27681fb055a0aac1e983d901fe040412e8bc1051e384c11381d703b200546f58fc101023e5c4d146fb89ea1bea3cfc3ef0522207c337d09b20bd0bce1f781fb03fa135414882f30302096c3ff89791db50bce1f790e084b70a4441b8835100e06ec622867f0cde096c3cf87f919ae0b3c179425b81ea0a44114825d0fba151c16c825a99e3051c1fb4abb9ada0aaa205c79d0f7e102a4d1ce4506a51f0675989a28f5b0ab41f7c1fb03fa088417f8abb05421eb4651826b01ea0fbc2df85830b0e34f439ec82b14d10fbe39e8b290802103420788330d3e0fba3d6cabb05420bfc11082e903f607f41e98ca304d603d43d684ed09ce16fc67885e10b06161c69e87c10796) (ReplayFast.packedGroup 6 0x30c24184ef098215b461b826b03f614142e885ab077e3f6446d8c2a8b5700cc201811912061ce415080c3090630dc13581fb0a0a324a201c03321ce1cac0fd8739043600cc26a881f085216ac3df8403163516ae40f85ab0e6e1eac534472b8066439c276826d1aee1ce4180819b03f62724276826d04ce00cc39585df0b0e1ccc1468d491a8e44741a0472b8e720c040cd81fb1392182417480330e563f043e885691a6a0a32395c5bf07fe099c26a872b0a6918be11882330c5d1d4e87f873b92e6444a39cc03312ed1cbe0f58e808c5f13b47e08d2103b207ec54f424fa0ce0b1a0d9cb6b1766093c5ac4033836618bc3078d0f018630dc24184ef00660aa462e86728067183c1748d0f0186120c27784c112063b1c15080330ad918be320862e8db729844ff462f8c5e25cc0d9819f14da2b2a339c2510fad18be317819f04d909261248a5a8c5f34ec71986db036706cc67d867303661cbc0cf826704da07ec3178e33180e2e8a397c6730c5e1f8a390cbb316d609645314673833e06cc17ac97315ad06ce0d982f51a1e23ec61b87d70a8a03ec52742f583660bd4317c19f09da139c5e081fb1fb63f041138d2103b2359414642f580be067c0fd82f512e618bc1288ac711a918be4b983cd03090bd60d98607066625cc27684e717820bb426a82271c8a18bc4c584f105e906ce0d9864194c208de18d89fe836706cc6874119823230dc06184830c8243fc128823706220024006888303f620aa320c119033e182461b82e9018613540d9823706662af43dc848309ce2f04317898b1a420f4c7ce84208c5f229c0ec88a0846f046461b84d5046e15e63dc8ae90af2291a11bc21b033d06ce1548119833e30dc061829105421d4c24183110016139c304826b001a31bc2df841706b20ffc0fd821b19f60f3413582290232349411b81330c5e190439081b31032206c33987e68e431db43be877103722c2a320c7210e761cbc39c838f0abe190208cc81b0fce1fcc08c881c8ea730dc3a9819f0c12229c2338f8f0542030c241891304d51d4e0618483062230dc13585b107fe067c150860905d2135400681fb18aa2414873872b89e2085a0cfcc4b033e07f40fd80c3090638cc0c0841d09de0ab438890451a0e089a392c7590e4a1d4c166872a833f067c228cd9b01850a4e4248857107a0a4c4364185830a219a0cfc19f055906160c28856833f312c0cf831b052227fa0cfc0c3033e312c0fd848309de11440cf8c1515d13196472837b11a119ce052867288a31efc6e28427033211420cfcc4b0c0e07ec06184831aee0c44135800d033e1c742df8c6f208e089c45ccaf90431067e06184831aee067c74288b8833f312c3038c9f033e16c44ea8a8a9173030c24188b9044d14162e88c65084a240c2618da71d59050e28283668103050c0404c4b989618440fd80c309060a4480084ef120630dc6518c671a3a09440e14d1d98ba08f2651cc4b0c22030c24184ef186e09ac62e82aa9927244c3df88db1865319e26182eb1926429462ec2ed04f61302625cc4b044d31567238f7e98970ab40fd8c370186120c6258e8f1171312e1559047142234fa61bce33018522e645c82aa951701641a1498195160ec41d18a82816b0dbc05a48b989ce2f04823900b1171057e4c084ee82bb057c0ae4c3194862c5c1d58b2098572a2c6168c0b87562a1a545ca8b18620e9461e4bf58812237a41cca4b028e20e25f4cc33186e0e8c6154929920639f4317868a9107220c23389288a7714ec1e54a6f87820efc5374be588e20db25e3c5f902592ea6175823a974f2b9c0b08a0a96bb38040bc45a788e2169c1b44b31833a327a592ced70b4d2c4e3038d7c962308bc84a82c2938b27140c04afd85762cf2562cac5049e2c9a53aca7515120cb44cc4af9833a1152415c82b055127e6754910082bf057c0b089f8957316b47ac4a858b5a16cc7bd4a7b86da29fc80d4a779fa21c42538c1c70e0d1eee0de8ab885bb0b743dd4a698f8e207c5d4876c8e170e5c38545738bf615ca3d4c7a908122302294c86510da1d242948856946b0aac556828e943305fc6918c0e93df112487949c58212038c0bf485b9096216a342c8370d0a202a467cd43081609aa44ac97f12a5070e436874910ae070c4354875812a027400a474b8b5a16cc2a4874a90ab074c34b8b12899b13342a9484d909a21541668788816b0da41b380b5175520e66998a4b08ce3ea2388c1a3033a05e215ec27904f60af40d381ac855f1c4444a8839055e0b54388424d849a290a3ddc7bb05a61e6a16ec2dd05a2227a430cde7213d11c605884708f47215c3d182d1111d1e661658798907f1da463388c490232af4740825a8f63352419f471d8bb2312a37dcdaf12091be66e588750df620fa10bc81f0df2208206fc0df15d1030e10b80c3067a204210bc2171d8a085c2d985ad0b72030c0fe89271eb21c743d882ad0dae0f6242fc22105591ec62d985ad0b72120478785491f8234d41ec84550dae066c72e82aa8e9734d47e047478a66089a367c481122a21e42978e891f82139c24a912084fb2af43dc425b96562b9a10bc25b042e0aa212dc7b1119e030c2588c6b0f621d2c67d82170f621d2c46784b105fe088412d83ff018607f4367815504fa218c27684e70b6241d427885450e8d1b3e467874b0442))))) (q (q (q (ReplayFast.packedGroup 6 0x67e160867719910646435840d10dd06164918c46829305240cf818504460bfc061819109060ba47628ab90855067e0a481850446030c199819105fa0bfc1118ec50b7211540618e3303fa06042d684e709063c3c17484d507a61b3c48882a9078613c42a48fc10ce61a2c84e8216832306141118032830b05240c282ad05560bb41168746830b05240cf851f09d2139428c851d030a0aac1768bc1032238cc50941918292067c28e8059067d06161568148830724cc136414982921474019877b0f5e16b42d9849103223b344ea4149830612040a481fb030a38cc1888265001a14c477c84eb09ce16b43a581af044e14cc69082190486068c71b41af93920c046018242830b060c240831b030a147c27582230a322fb474485e705da1f8c19d89ff068e06ba0c2c183090205240fd8ec50b72139c2d9874b0a92061468782271a4222e20c2c4811d8a15242d985ad030a0f4c215418588d6158c13a8191044e0cfc4e48b851a7234ec8504183829209b413380e503f60c6c719803309d213941118519067e351c18a802717ca3a4c1ab87e3097d05260c2814909021be42a7910307de0c045c2821b1a1e06642a9818308ce14bc2988f8d020e0a7446d8bac8df3147c2758519128e38d21f7c1850292153c88185b3089e089c1778149220616b42d989d50a9e25cc0c2848103fa0fbc0c086f90aa614c44ec8aca8df3153c4b9897917590fbe6b8833a830b05240c282231a1e440c180819b0902154c0c183d30a5e0f2a0c2c149030a25cc18d814907de12040fe81fb0a9e154c0c08d190a5b2f2c56543ef8902017c47387870aa615442968b8509d61e544b983ef13fe171678b9088830b13ac2a84149830a13ac111814912e622945d9435180f243aa0a4c1850a3a088c4b986f904aa05241e684eb06a1110e4528b728293061427284e90a3e14740fe82230a3225cc37c825509d613541e98b9f0ac6215c0dd82fb0d061b540a481810b8a110c3c68b6c82930ffc669844302911be67198edf067d1a5e436874906f62192339cb5f21d62be41e942d585aa225a317ca6115a50dde1bb8877080e21c22e8c02f2091171602f825512f105263a681b910ee216442881491a2d16ae72182548af33a64592439381c60e4a2abc1471b2d14ee17490c28a53026c8834297852e32e2282c00921a513be23e8fc8898f068481b44c580ea2b02261c83908c634ca20ec2550aae31a21f6cbdf21b1079e0338d1f1a36079a1e3cccd198a25121e1c2e905fe086c63d43bd9bd605fa1cfc00b192105760ae8a30870f05f40a08147073d0d463a287e10fb61f4c2a18fea869b31b45c142cf99660f4a147cbdf0515070e1a3868a816f38ec15340aba0620e5c1ce8915041e03aa019c1fd015630dc01981850302067c7c181c7054209ac4308e7f1206107428290e718b102ae0fe80b7015600cc0c2826704da07246f38d0f03f6294411382ef038613b41de8607083a1c7448241c384da040476389030fa2391c70585e109ba2a7a055c1fd006602dc0c2826d0156099a0afcc7318ee421c0bf40ab820207246f38d0f03f62944113815f0e2e131463a85090155057e5ef80811b86005208cc4670aca3e3205bc033016e2e140e181851c6604040fd8de304ce046431787e30fa239fc233843702be0fbc3458c8682bf28fc3ca8509051d046608c80b7838606140198e330202240c05b8ef30bae17540fd81fd1c8e1dec3e8815f17be3b9c146415f838e0ba42628c7502fe10d43d38344816f240c0e18185006638cc07f810103f607f40af8227059e02dc73e42cf98ee31cc0408015059e370c3e842cf8f3e0fbc3458bf2816f118463b89031d86099c3088ec71c6603fc0808c75059e1f4405b8e2d051a08440eb83ed1caa0d443458a6117362e5c1d08b76816f28fc6898509016e0a142f642cf845e391c3df8a570bc21e54147c28f016d057e0fd8903030a3b0c0e180331c6603fc080816d083e1efc3e8815f08f6089c057864d12fe41441a2415f92063b1c73e815f0b1615ac86d41c384da061601981c3030a030c24184ef098e130c723819f186e240c167860f1a3a19ca06cc0db01b22d82167c033038606140cf81c7186e07f41c341d383a61a5c2e24185830a1f5a147c00f03c5061601981c3120606146348e81028a155c0fd8e470bbe178414782cf039202ac0d48df4859f100c722868a851f070c481818518d23a0401981fb1c8e17541a6418584aa070c481803303f607f438886e3051e086c4b982cf0392141c726839d030a0f341e18dc1078d0b3e147821b04aa1d4a147c03303fa1c4412a81c31206135414781c91a1e141c5f18a551c9a1e541ce897311aa120c800836b0a5221bc42b82cf109d096637c883b10b6216212ac25904a63fb451d425384aa094c527425995962b7c12c8a38851f00cc0e181fd044e071c1c341c3806613b40e180c3186e0c44004819f0c1207f40c085b1083a1b8c10d84ed09ce13541548bc120ea2eac14785050af1070e0198d7900662e144b9853b170a070a29dd0e70805141627684e7030243c437185b707a640c429d440395a62c8412a8ae6823300cc5c28226806700cc873811884fb2af43eb411982321ce410d80330806135413e440380be046601984030186046424189290066100c08c89030e720a8476382ff05d2) (q (ReplayFast.packedGroup 6 0x8c258870b067210cc01385e30b8a07fc25584911a922e1411381ed1b5a3eba385c0230b8a178c76781ff1f0e223421980870df22e14113820b03da1dc466f81ff1a7a0c6438547719f0e12ac2c7873909b2040407f8c771cc11c2e5c2822706de35e43458a61190d1be60118ecf03fe22342c780871af201dc66f83191a7a1be43458a268df30dac1b786b598fe245c11345e3804612ac24884b1111a10cc0438d790aae1e3469e833d0f1a24dc1e942ed85da3a8a2e2c023095612442588f87111a163c21980870ee205245c285571a7a1714490898b0f0e1be449845c59c2612c2219c5c503021314371871121e2021c0118d79095635247c387390922262c0ff8433063200c4022836b14e237ac78d868b055a25cc3e145c58302131437190f1010e008c6bc83ef04d640c425884ab086612441e58f34886712c4255888d0672124421944c5834a1e021f7c5b50b5e392c25540879d0611fc1aa8337010e2e140118d7907de07fc49384c5044e07bc1068e451d2e060434584d904aa09b439d44d98b6a16bc2958a2c898b3a5c3a94087804612c419b847f06aa021c1f7c1491c661d4a043c47f06aa021c0ff4355813a0c42043c47f004612ac2488f871d1e0cdc4468d7903f607e449380770b86337c74b8efb1e9a1d4c388836b072e1a2c62c40778e72098c0c085b50b5e3d62011cd79044a088c2e28077004639bc5a080871d1a0fba043cd790c0a088c2758ce3004639bc5a08077043e0d547248d9d09fa129c252831b0a1a165c37f8f0f010e14ac23582ab096a245455d839713622bec00e84d90d690d56112871f034606740d58ee50e2101de30284eb004639bc2e08b41094e129467182231aee05dc0b9816d03fe146c10f831900ee0d9c1aa407780ee0bb485c86ff04c60a9203bd0c7219a1f4a011ce830046089402e807680470894011821f09d6124c6938d9d023e003c6c185c3218a42145398dda80ef008c11186050dfe3b64802807708fa13e43e685af129901de275860519c63b646bc8077210a177c1ec84339e9a1c2a011c4fd00ee13ac3028ce300461c440ff831906d5008e74186050106008c2198b411c96360a219c077098a02542198a66898b13f4275860519c60604262902106d501de275860519c608942f180771ae2153c6ef902913ea1bd44158813013a05c40b58d5b0fb520ae2f180770f99178e275860519c6088c6bc85c3218a42147f3817702e605b474b85e30b0a07fc40981e5043e0d541e286ff052213da409c1ff063231fc1b5407782ee3a0c275860519c616bc23e81ff0632146c10f881306d601dc7d3481386aa1f6e23e84af1aa210e43e9c2630dfd1f3630284eb0b82170c23e8e6f1aa20d5411187cd0dfe25c454c84ee8f9b334473181808f73068c0a08e6086ab089430284eb0446338c3dc8059131e0cdc02e810d062a39bc25284a706aa40bc0fc8a5e8f730cdc11184eb055a13ea3d7c223055913ee1118d790f5e17ac27f902909fa13ec3dc81ff03ca25cc27b47b9844a05d40b790cd1dca1bfa3d7c2231af21eac3dc86050f9a39bc2528b41218e0bb43d747cd844a35443ddc05d0dfd1ee625389731fa51ebe3028cb7218e211c49647ab8c0a148a362c9730d7f0f4c56b46bd809a1cd2358c6b10359195e7358d3d0b0616ea151c2a31b15145e68f82a39bba0a8a15ec101006103b615e80ec89c7181423e85ad09c6145c7fd8a2c8adb144419484da89672da45b683a116c910c63d586bc87bb0e040c942b38272355a09fc22500b9037630782e90a561b5c75d88b50a462fb42a984a50b5e17b447d856c80d70a7c2fc855d09ea028c0dc82e7022e10c47df84b30cfe1a0c33d86450d7e065c32b812f1cb201ac1ee80dd05660124025813e8d7b0f344848b3106d9064e0dc804d0bfa0a7c0c98d86831f15742be838f1cb21af435f86c50cb2063c68647ab8bb217941e68f308f4317ec2fc88348f1b088402c87990f1a2b5a3ccc22114c11e36112833909611bc61108058837b06f40dd88ae81132b745008adf159a2b44565802109761bc40444787844a24844c582ed1d86211a3bec47d1c0d031631d80c48ee313ac06143fb83320fea3b6c14908a109fe13f81de8ecf204c3f285fb0f751d665498bd08eaf189c5524293844a0a4a12cc22504b206f40dd88588eab07140bf80ff020202a2212cd310e2a10923a9c1c518b51d363a6832f21751d36611832513e11d1e4f28c41064e306a3a2c98118551ac61e089fa85bb0b7435844999fce12620fac1f503fd1ce64468df68e6f38f44ce40a9815225fa15fc21d057d1cce2c4872b8c0e16f2339c84d0ce60b5c3cc46038ffe1f2c40c8603103d0fce5ba880c834f01f41f981a6857f303c0ff407b80f6069c26782be8e2f2204659447988f233da37cc96512cd1b3e11284b08d472df45298a6488eb1a8c237847518210fce1f983588873117c21c4211842241c233bc4851e1d19ce7ef87a086430c84540454f8bba385a208c86f082221aa299c22519f20dc2126cac3049a2b9a297c6451bde366228fc1bb03721d5a1fec3fd0f9a447a28ccda3067913963aa8edb0ecd12662de8499196d11060e0844087ef13ec2b343ef8e221c7a1e1cba91f6d0a767c083f684731b5c156422d874a2de210bc013047207da0d7c57f0afa2262079cdeb01e5) (ReplayFast.packedGroup 6 0x16f42c485c307fe16ac49a41ab8b0a36c20c5c09b14b1025e3f78dcb0ff102260448265012e106c818808900f6035c05541019d4a1b8a06bcb8514c102ae51c8acd07522b5204bc0872052008c3d580890302025404e80871a9640a46ef8b851af2025c0088e550fc609945698ad701e2070a04bc0890302021c2e185492042352c8148b8504ca027404a801503f20bcc1138de303ae090a044c087170a01ec6bc80ff0112377c2a780970136025442a817102d62f1470486ff21ce1f8c5694097810e02242e182611bbe31dc145854b0a92008c5c287e3012e089456d8e131051025e04381ff2052377c5c28023012e089c10481ef20f9025e043902900461eaa044c101011211a43fa817302da05dc07f8023010e2e1403d8d790dfa025c1ec83d3067e07d470485e71af5025e04b833b0155025e79180968157251c7948e0881132e1457f8087011205dc77d81fe8113008c03d8087170a35e41e98a6108360f6408080ff02ee05cc37e80ab0e2e042406b80bb00a20874053801503ba40b4030856708d6152404440d78d16035a084c47106d1035e4b0864c81573c8c6818097868a31ac41f8f2f1731021e055808709d635e4794805d019e155c3ca809706d20dc204bc0ab010e3ca402e85570f2a07ec6f1821d03fa18b4275807b0046030c5c284e709da13546bc8109004e3ac402d83ed007a035c04b892507a21e1440640d7847631c414940ab9af213ac04380ab004620fc1ec8829186902ae6bc8087038a026c299821d021242ac04381c5013635e4299821d015631cc06b40ab810e13ac03d80c3170a139c26a8d79124202aa084c08709d601ec0618b8509ce13546bc8d4b124217a4055c3d912e602aa043c1490136021c3a980a9838a014c0288706810f052404d81c509d601ec0618b8509ce021c013805103f6033c8588deb1bc624842db80a9014e099c36586fb0fc624b2054cb5d12e624b2043c1490136021c2dc8e12810f052404d80870b6e384a043c149013607148558149013607142758d7919f2412c27684e709d601ec061821d170a13546bc81fb1bc602a42d8808718d216ac7408f9320e902a60fd8de309d601ec061871d031637f43eb407b80f638cc05440ab901e0962054c07b1b36052404d87c90ea5021e4b9825880f701ec043848506a9021e043807b090a35e40c090f10e221b8c18881ff001600340148efb12d202a408480ab03e6050e49283d281571d4c26281810b6a07fc05583ff0dc643c40118d7907a625a429f83cb10f2154c2ac894b048609943458291103e1e8421f86d10e0215ca084c07b090a0c44189802900460d0a055c5310a5638f41068fc4815312141b5836f1c723f142988e3c810f35c403dc5c300f635dc230802f010e07fc7f380230f5602ac0d481ab18fe38f407280a9086502ae7f385c3010e07fc77d836b00461eac03d816d02e603d41ff8d7901560ba41108b85035a1a2c148810f1ade207a055cfe70b86021c0ff8efb06d6008c3d5807b1aee118c017816d02e607946bc80ab02120874825860282133b3c1138c63035a37b40f6810919061f42055c17307fe35e4148805901ae14a203dc5c3010e07fc77d82ed1fce008c6bc871100f602ac12a836b0f562af434580590ea5031e15686c481573f9c176808703fe01ec38885c31df6008c6bc836b0f5602ac34591090ea60164136407b8c12071c10d807b02f102ae0438cdf05da02ac3718d790e760f4c819826a81571b8c0118c59121a0f243af40878b860bb466f8fe7004635e40bb835508da118467089b9010e20c41b383d301361a2c55e83bb1d4a0f2c818826b10da2c745878b1f135a149c582849d0976195473b408785da008c4dc8cdf06aa118467085c3195605dc04d8fe71af2021c75283c8810f0e5c62c83670d1500c60638bef0a3d008e01881fd0062021c011809b013a02ac04a8d7902ee40a40a1847d1a92377c39c8263170a36b42e2868b0d69171623882f2828703fc39c40878bc6008c0438031013602ac767847d0b1e22347c384ab1a921364248809b1af21be40a1868b0b891be653d8ce88b8b027404a8f130b8a0e1c7a545c5813617122f1c0230062026c04e80ab1d9e11f404a858f09623e1c2558d4909b20ce454c87b902fa17160ce81c705e707e417942ed8bae3022055ccdf0062008c2c78ce10046178c01885c302de05d404d8ecf1dca0bb40bb8cdf1fce025404e80871af202ac304821b0b7a177c1b3833d01360f4c75283cb216e2962055c88d1d9e089c1b7868b0b8a2a7c35a80ab1f2a447419e46b58fc60aac56945e3804612c22e2c20f175d0bb60fc803080ef0ab47a382aa806335e403b845f08c611ec23e85c307fe00c40b9816d0b8a08843c6821d05da4334807875514c224d4156841d04ea1b122e2c07708f607fc2f1821b0046118423e84331fce170c66f831907fe35e42e245e3806201dc23d847d00463f9c11386f9170910ce10586b4857f3b3c3264031804612c403b847b08fa337c0ff83191fce11846bc8711057e00c419c836b1a7d00c603b846108f60afc3718711004611f42e183ff19be07fc18c8fe7010e35e401885e3028a10ca2f1c71102f2071c2e2c36b14c214a63459052886737ac607820900890afe78d8529057d01de01184330b8a178c767870b0ee201dc32685c28ee3))) (q (q (ReplayFast.packedGroup 6 0xf7c0ca8e58857f161c7f942b186b20d441a9428f8a3a2752134c74d0e8d080e3508203136626aa101d0b5160906de82681b7149e0e9459341b787460ec4522403989d606dc06184ed1aee0a444068149010e08843bc82030292021c3bc9059103e00e477e41b7836e2032101c7ff194e27fc40f41b78292088453081fb03fa021c000894f1a4a14b20d5c99f06522652018c1c11b6600c20cfcb1d08e62bda0cbc7250f3a0dfc157412984460162036c06d025105ce060862680af015c74d803b007a401a0b6c1a3033a05ea0accd790aa104a664b8695006e0d7c1a583168207040c1a68bb88207040c5d283a716f9040e63683a316f103b60bb85c2819f140c0d540ab9a760196076806500ba05240ff817102d63b942ee85eb1d9e148c086894680cb07ec0fc80ed062a033c00281ff00ca373410d80aa80cb07fc00280cf1ae203b402e8c7302061c7c10f8c9b10fa28645308065170d040e0768a61044e39147538ad281db35c43c68001044229841f940cf82da05cc06782bf000218b47948e0905d2298449640cf844a017418a864d05de0bac0a4800503fe02ae43e81f6815300040a440658002351c19c8335039205c403283bb07a502062d08b7316da16745b8406586362b6c5668473159e2a8c1e38a0080a712042718a8480a32d9c5ec856f17b900e611082ad0d960aaa000c6f10001000e29a80ec80031e6456780810f322a8c3cc80d1140200e43cc8abf000607ec3cc8aaf0f322b2c15880390f3200040288053043a08840cf87c705ce1e640688047044a0c6c3fd87c70fde080c34d81bb188a19fc3418645032e04a40ac80f501521dca001c003066a1e6456b40038f3203440018a0080c735ac56d40038f3200e4040805100a60c6c06a80cf0f1a000c0318061002a01a403280eb18c602aa032ceab12bd018e05d81031599000e05d800302062ddc5c08b5716862dfc7b286e90cc21e445b240038002089405d800300c201a4032806300ce25745a28b4912b62ad45a18b4b08e61c34288856d063e262425a84b9096e06dc1ae835b002a06b436985fb021e321444586dc820723fc710403980721e6402880530636040c3c68adb15a6033c06a826901a202ec1c442699d5601fc86b410383f600e61c6831b00a601443cc80811abe034406a80cf125a28046d780150f1a2b3401c826f02060eec5e6807d097d040e5668adb159e2a8c23983c680732b6c5678aa308e600e4311894481030f0c068805101aa27ac067821d1b42119c232845f1cce39a43cc8053010207fc1478cb30eba046c1348103177e119422f91210bfd09a6029821d04d23682147cdaf07a218c4404408180a608746d0808104d3117c188408181aa034410e8e6700a6368424b80511caa0f0c067845f1cd209a41e88081209207fc3a58ef884d31e3406a80d1043a0cec73380531b42125c0288e551cd20ea41e189eb019e0db414783bd04d20f4c55486070e2644521dec0d101aa08746d083c30f1a0cec02889eb00a6399c24b828f1caa39a41d480cf06da0f4c65283bd0832437a1e1c0d5043a36847338e69019e01440298ccb035a0a0c1ed8265078632921edc0d501a208747338053019e39a40288da1199606b464181f104421e6408180a905462b2a1e8cdaf05063f8400a414d829a34921c4cadd14022b3c568851107110f2607c80fb0edd0f0e10480051b422aa413343a99ed61c5a1c6c0d103fd0b2e17182ca86df08cc08c427f8bbe175c69a827e86471cb43ee87df1a0a1f12179c5d704f60f0a166c2e308120b2e2c0842f0ba50a8e3d182a30f360b2c3c542a3859a0b5c4274293940e0c4212cc4b11aa21bfa0eac4831cd9070e0a4805c8367146c5f241039e3e040c0d08b5c821b1e34086408d88fa13644874089897a12ec5a6400581ae021c56e80d7000a01ec566400581ae02245c28087000a026c04681b3044e37b46b5886d116222741658aca836701ec27d408d81ae008c56d400581ae008c04388ff03aa35e42cb81550366288c01081c3172a145c5a48efb04b21a24349868f0d1a1a5431b86c9196a023404584df08b2001422d84b705260c640118bb50b2e05541ed8ce3082a17bc354831717150a4e06b802307022e7212cc021131a0c120d9c08703fe035c011808711fe165c0aa829309be1ba437786950d2206cc0e18a1f0646286a0d9c1b301ae021c01188ff0b2e0bcc77d84d100fe40a4639818104b210dc1ac429381ae008c04388ff036602242cb84b509760a4c1798efb205231cc0c088e70546096421b42f3943a2e34194851112d62512151c35917250a4e25d84b50366035c044808707fe40a4639818111ce096421b835907422e3a12cc38d21fa1fdc7358b8e83ab035c56b41b38046021c2e180d700f606cc5d88475176601ec5bd81d5144205dc65f41d58b2e05540e18b911df60a8c5a341c380d232746ee8dc88367035c0e180871af23f9c4808089036618142e183ff170a24d482584028387070c6bc808700460bb41e983d9036618142ee80d7011201ec0ea41f590a62d5453541d5867e07541e58ccf18d243fc73987c283ab06840cd81a91d4a2d720e1cd79010e0f4c66f8716836735e404381c30b7a160c2c480d7011207d40ea81b31d021c820facd79010e02245c280d70b860ffc49a41c3810e035c0448b851af2) (ReplayFast.packedGroup 6 0x2f6c2ce8bd6887f23cc1b343f192560d7c352869886570fc4195874086f313dc1368d7708c23afc0178379087d13de742826d1c663a844a58d7708c607e4205ce4708161f4221fc31b04da03fc2aa822513fe10fc03c871f193613a221fc2250212087c27481e509ed102e5e2809d10aa19ac13643798522155453040319412437478b86850bea00c21aacc3b0b3e30f206bc2910a423bcc3f180d704ea0d5408686ff06660f521aac52105221d547798cdd01ae102c3f1874f04ea08941aa8389094a10fc58c90dd06f228221aac29101ae102c2908ef3044a282437f835513622c640608a0e88170894253847f0f75035e29082911de6124c10f8da30eb2035c79784af08fe3c8206bc52105221d54779875919ba437410f87e31c52124c0f0811f086606241128a090a36035c25386570c62102c2ee837917d1195e148875f04d90de61bc86568ebf035c2ee47598a420a443aa8ef30fc6124c10f81e1023e00440c4851b0a3a035c3ac84a70ebe1774148826c8ebf18c41a88e1520b51d6624981e1001e40146c18ac904da07dc42a81fe8eab088c4b9474d822e3d523a3c0871bbd1cbe2d785b509f50b2609c8137115a223c11782c88e4b0524184470f83822cfa07dc0f901f61e2232bc8011eda209201ec03b007a195a062c0c51239159e52383b3165d12fe0a981ac87e32ff45f8832513a10d461a885fb06c23ea41df83f085af37ac2b340f781ee0b5c51d42418442097c156423d9a6a07820a0c0050e4a152c24284bf055a14c411e82410282003438784371ca635e40e3860919ce0fcc111911d067a20fc3f544bf800a1cbc6f18725090a152c23e8d790a6212fc0fc8b230836197c0728e110a620fdc88e89d68e5f05146f1800500ee07e47c1463b8c76111a392c5310aa6097c002418f9282063a36ec9410db9192e4a0864a8e43250470f470d9282399232cc9410cb1187e4a0861e8e1715242a58e388e0f33046a646fb866a3afa37ac551085f35e41ec43db94f20f6c2178a948007000c12846ef88fa14ac23545ad81ce074c6d2428f8b6616b414746d38a3e12ba368c419028e07240bd457981a215e2365c3e509bd14ce299840b1a7a0efc1f184fa8d93382c2f646c58fa20bc2315cef1072d005e4e380170c550d8e0df8f9906c51b0e68782268d6b0ccc21983390dfd114e249907f122a066c1ea84528d630d841e54435834210d2354cddf20520d9c29d85e887873ae41e1428f9d720a3a1deceb907790fce75c83f28d433ae446b469b9d72329202bceb900ad0a4e75c829283173ae40c544d99d721362046ceb901190fbe75c83ee8d233ae43aa40039d72000a347ceb9191d133675c84cc84233ae410846899d7229ba330ceb91775102e75c840a8caf3ae444a46559d7227ba326ceb9119d18c675c897e8c5b3ae437d43519d720d42311ceb91665180e75c90068bff3ae457945fb9d7241ea2f6ceb9101117ae75c864c8bd33ae460645e79d7236ba2f1ceb913f5132675c84c88bbb3ae45f645d39d72420a2e2ceb920dd169e75c90728b433ae483c458d9d722a4a2c0ceb91fc910d675c84348ae73ae4772456d9d72374a2b3ceb912e90d8675c83608aaf3ae46ff454f9d723c0229aceb91ee114ce75c8f108a573ae429545299d72389a293ceb9139d147e75c8e4a8a2f3ae468a40eb9d7203aa284ceb91c11141675c8dd08a073ae437a45019d72318a27dceb90bd906b675c81ac89d305240ff44e39d7227f226fceb90d61136e75c86050b0e392a217c3af085d131e75c8c5103ed13160dc8db889832e6c61e856f187102e675c8eb5017237fa246c2ad0dfd070e11281c2874b0dc41128149101a089402e851d138d0dc6112814909d20c2215cca9d06e10a9618a9008841b3ae412e80e505e612fc152827918a207ec0fc885f074a0834260888d1d020aec15c8f590b7a382426288a516421cd4060848c898b229450a44c19d72146c57e8d14874b097442f852105fe22343978226854b09741d282ff054912fe17e82ac841b3ae40f5820d1679123607282f3074a12c413c814913e6123477481fe891b3ae42c781f905760ae44c88e4b0bda06b42558c2f1e720d944ee89e5091a276a1d2cc7d074a146c446429591c2395c14a44b98a92152c235444392e61544221449d8b76161c32b4475890214c46c9846b0b5a16cc69a43a197a60e845e1443f8a42146c28e81b314ce0db401281a303fe272c745443389fa391451e421788d607dc2c68216885f0eb4527441588fe0c42029ceb900a61df2204c509044d0fde6f0833e878b3a7c1e2411989f213fc08c90ce807f00fc764800118990fce02c82fd08690fb611088a282f3071c0bc43df836a1e4a1edca7920aa0ebc629432186362ffa02ac00100a906ae53a8a7d14ea0cbc0d5431d863a0cac190431d863a26621e8c3711af21c221e3cd9d067d006e521801b13590f0e048816b19063f921dec46b19d613042e043b19f420c44005800d196101e603c847106ad0ca62838df8834b069419443a9801e14121d2c6c313850ace20482b28747179c3ac42bf8c0e0afa179c5e505e50626020818881af0a4406b438d894a0fda1c4c78d00b90d6e01285a686a3265c83d434d848a20421a5c47709b50ca60cc8f68862f0f3426342ef80122f92175c8a70b850ba60d18500832b)) (q (ReplayFast.packedGroup 6 0x4054018800300da066c0d48a991c6635dc07680790a0211842318245073a33841b48097012a2ab2036c089000600c401680e303f201bc028866b1cf63184707806d08c2118c2e1824519c203c429a8983002a04241ce8045015e049404bc6d71e2e27dc04b4125844e385482e40f1833a071c02288750cae0aaa044c06f00a200b43358c6100da117c0c4808902e2071c7ff4089835a382c0b5808881c7026c0284089991609aa037c02d0cd601bc418806c80f31bec036406f80de100c0288e7b005a09b47198d770df605dc076817101fe11842318031073a33841bc809b03f2022477f81d3103e115436b85d90e7901be028802d106219ac0368379005a3184230883100623384335806d00a209b407f810902e2000c231806f03f21a2c22a85d70baa102a038c23b0a7208fa037c0d1000600c40288091044a00b4707866b0b8601b4136816b217a0f0c2c0812100de1b5c84b87e3010101be8738df3209501460168051013e01bc19a8cae80df01bc016866b00f101be037805181a20142037c245005a07e473d89631dae027c0fe806f1b6a3184418866b06d2118c01880030b860e7403880e320920a4436b823681c71ed404b868b0446074204bcc2d187a022460540719dae0e7404f806f00e2198434d814f058e2a3475084550d161d12028c03101a6033401680030cd6014434781b680db000c018802d18c21184670807900da05c43eb80e3192a31a42ab80cd0472025a071c25b1dda100a044cbd709823bb45a7406d80f200c463084631c1e000c6da85c3204201b41949031073a09440758377038e25cc49a406d80061d140188c6108c23384001807920420da4231808900da4424112809680db39ec6da80031c1e3184236803108c233842e1831b087a0f340364089a0422a6412886c901a6072404b407980be000c01881b700a33184231862b073a0f0476b80ef0b01000e0188db51cf600b43358c611c1e32ac2308ce100f210840718427079a112c224800300a2027c76b86610e6601bc08489b9157a053c3bc886710ca21b4434884f09e617e4166405181121cac2c4885f03960a8c0284089819a00b405382ed0e5609b4135858901e1000e0188079084211242258427005a038c6308cab1c1e19ac73d846119c200b44dc8fe70e560d9c2c48089013e1984037814f00061a5a044c72b0b120bb47f380cd011209b413580f1829e18b46458535008a428a044cfe7019a1f5c001c2450006095203cc03100f203c40bb803118c21184670846d1956383c016866b1b6a0c6c73d843d079a0ca46bc806d8112293c51d8a4d0b3e01b454888df071e2362036c59f0a22290425d88df11b2135c1c786e903f201b2044cce101122cdc59a8125162a0d7c58641258a220e1435686af0d2a1bac092892f19862772092ccc31825022667083ab03f202246148c1f189e27a41f88b528113022403686e9024a33fc5f0412581121444376406d824a309c60e89e700da2d42092c089160e12242a0861481e305dc0188cab005a19ac6da807b083e0ca4618407980f6107a018c125013601e4092841918c2118422f8cab005a19ac0a581510062025e78b8a6721cd00c605081f90f7e106c20c83ff010603c4111821f14ce1a1401880970d0e3754220880681e307e40c887bf069a106c20c80f1015e086c10983950c22193439d40f183f21efc1a6841902ee0ffc04180f104da0c8a078c419083607e40d4819121921efc1a6817707fe020c0d2818b0a160424078826b0645062e1b384fb03160efc81341a585fe18420c8c1a908320e442ef903e82a300b403c814b00de049420c817718c21184707866b1cf60d5c1d88365068e252c8738c30829701e409281770c0610640a5414f84da09ac2f382790485052e08083d2824b01e46558e0f005a19ac6da81f901c6054474c809f12c63b5c0a5806f0f7e064433084df062e336c0a78125034a09e4128826b05ba1a920d2c26d1a1e0bc42214191889610a47f382ed0a7607420a8c02d00f2038c630846108be32ac707866b019a034c0c881a11dee0f941f58151043a08841fe81df208e17b4156828b12e60bb41788aca832301e46558581005a038c0fc866b01a6033404982210f7e320c350825104d60a8c35240e3820a0e4c0f480e10b0101e6016819100f2041407080e30b023b5a03cc1911aee118c2308e7b1b6a38cc6b8802d028e03b40b881a5012a0a7469980e709be0f3423880791b2a3a8434589f716350a760a38f07053a177c2ea85e11b120d1a0d2c147019a034c04884df1e0e43a414e41919b6a07f40fc87bf0322089406680d30136024c10e82211cf600b4630866b08be11842e181a5064e0f4c22a85d50bb20fd41b68356864f26ec43c852903be388a0d2c46309be03ac2f187a502120f341df8b5b0c2206920c8c1f90f7e07f46da8e7b005a0c9c47481911d32027c76b814b215a28bc0378d7f0a6e3a84335839b09be0f340e8868b05fa0d3482484110981064619388e903f21efc0fe8e7b005a33c43fb8147012a40842838d9502fa14dc750866b038e1a2c1a683d3072a00541d48fff04da0644260432780ea258c53f902102fa071c630846106ae1be438f8408864b0c9c1928a888e83144419788c48d4b3e7c51d469981f21de232bced7046225b22facc650ed5167672289f889ef) (ReplayFast.packedGroup 6 0x100411c831b1e1a3c82200c31b027d0e2608683130dfd08e618d8239044a3a0c3dd423986363a0c112831b00ba3c84742831b044a01744df82390a3a4314217840084730c6c28d90051db218140ea847d0dde136c158843f0472097c13181810ef2057415c837f089d08e618d847d087e08e415c840f06260c6c1c48f20881f0ddc121431d87660c72194c32909f5103602f878f1471102e1568a3887f70e941fd4409914a0f2452744079bd22032202d0af05550fee1fd876c8803088c5e543fd8492096a1fdc281044a1142192c325044a443a151c52105450fd602f872314710e161c2834286f70dec38c43eb84be15421f2c3e30a2d0c8e1f5838906720c8c1f243f192e605ea1f5c389067206441f2c78d21ce043458c43d7855a2b5a1e1c1b5080a11120ebc009001e075c6d643218642271a1e0c9c70de208845308b74877b11f41f78f5a87570a040a443a99d7e0c4c110826d12e6381451c43a38502366a1cac225221e3cfc1b94281849e0a04000833e85030544112877a8493039472041f58afe0a020bec1f50491051e68781c7028e1a7c048817c87230bfc02c42b3900a0acc4014365840e387410242b3856617343a641ad8fc60aac56b41098b1e21ca076c4f717b90246076802b035a25bc0bb816b02e20d940738e7104c60e54048807502121a2c03c8391061623721cac02b06ca39c407380ed035a25bc0b581710a120e447c283950542088441f8766872b05c40b5802b06ca39c485e858d1dda0aac55688f7122a34ca1b2c365055a026c07f826301da06b40b58171072a248c2848390872b25bc0bb883f17d10d9611080ed035a25bc0bb802b06ca20fc1858f4a86cb05c40b58079035a0e42076c7af044a05ac0b88505035a098c0fe80ed12de05dc7c2839116520d944614391867a39e41a141ad835a05dc1e98239124600ac776817102ee06b41e984550bae1b5c0b590bd0b1a28d21c2c003067d06b60bb81711d4a0e140d683cb0bae11520d6c1ad07b10e160d683d9012a3bac04d85ad035a05dc1bfc6d713c506b601583cd0006026c0a4817102d63a940d681770722088c17f838506ee039c24e84710d160dfc59083ad16350e460158eed055a03fc0e985c6870b000c0bb83770d650dfe4fb8bf6818707fc1d280c286f318246714331898633c2026c04d098a18fc198428787460a1a129c19b086907d612981f4834f13240d342a78b220a9a068c0d10629033e27380ce85df0044177437784c6017c2a880871af20f4c15682a90c12338c735887886e30bb47f385c30a6640fa1afcbcf16210d365e790e2831f101c0c74215845e0852143c4e10bfd075623e84d883871a4478d4193848a107206ac68909c502a64b987e3045e0a1a01ec1d50152017406a8221044a2ffc08681c3008e0d3407a8027007a0d7c0c987e30bae15ac1eb435f96ea20545e387fc869b09541368f2b12e62ef45bf83b3147100f601e8d2c83870d340e18ec4869b16e42d980a914520172192ca37101903ae1af843d0572240421e83ff069a0d7c84d81470bc23c1c0e282b9015a03ac1ff809b0cb60c9483b435f869a10f415c83ff107e13f41af85870c0a38941a783710a5622d4235840f09b61de404387aa86e3181427585ba86bf0d7c1bf8365881a231a1afc40d0ed50d361af8225069a0df478c435f869a0dfc2008764869b1004460432b9f5a0ca683485690aca21fa090c77908262fd208ec001015a363c08e812101e10c9e04e885502e2155a03ec07d0ef10c96794850886130514117870282f71de402f831680fb017c3d6406d83921de200bc17b064605ec00b83cd10363db42264017864a05ec305807d044a093c406830b1d060c241898017001640642319003156201b2192c17b10620c8a0bdc07d0446422203ec225064a01f427e8f1680fb0c941128f1716123a1412785230c1a1eac192894b00063924533871f068e068c0ce81a9076201f40bd90e080fb00bc073807c864b2c24112806f04461b6a191ccfb15fd0c5e07c8a3884770b6411d42f98572240441f424f86e2093a178c3251501090e0c08242849f120c39281fd03f608846cd84830636000401c894f1d8e093c7198f1b05bb1de45e587ac859b39ec37f42c981a20a92139c11504e61b72163c1ff09d2356215bcba1111e22cc164857f056d0afe25290ca854f07cc16142a38a361bba14ecc8915ed01f6238801500fa0daa134c2251e2d09466ce8bab0a4501f603e81ac848705743bc416182c21de211dc5f705f216a211bc54b077908b6233846303c241fa0e5c15d0eed06de13582ac832743b43f14029832600a20d2c1830aa1064e70183350322380c19a800100b2088c8738bd4832333ec02c40299c060cd419b80290cd62f9a02dc03d00ab015402d418b9a1e0f620a8c31b0071052e01c85b70b620c6c0a5847b0da5052e18d8d9b16e904962eb85df0bca391c2a740f19b52403a077c6a314a608b2071c847054e28e204bc6bd101902261958fee80f303442b9406f90623a1418d83130616005c1848d9b04d200342308463073a01bc03c901907b101e63b482bf0a863ff41c088e480df00341ce800b06360ae41ab82bf00da150c2fa406d801a0e747508ab31f6201b422586ca80db0fec6df405183261ffa018c0ef1ee5000e016866b1cf6014403780e303f2)))) (q (q (q (ReplayFast.packedGroup 6 0xacc2868cbd0dd618641d282b30a1a0a7218ec3a5163d0bc61128ed505e20cdc57b83a501de14345058b1f16421ecc3468cb519762b9a178c1290802282c1d2850d05e2008458e8b1f0696116c78142f1802e2bda158c6eb0c320a766768b04846f0e940ff420581de0cea02dc02700b505467e08ddf0c0e08dc2e14053874a093c0a880531bd200e205cc8e70171052618d89d305ba0bc44cc4113829220fa003c1110226001a0e2c3b3074e2a0a085c7311399022618e808881b7186c1d981aa81a717ec1b083bf07c9022e2b38afa80f7034c2c08c830b41006e00d8225043a08843e588210ffe13d40dd8a611052331a027cb21163a15bc569401d8782203200dc01b00020e14000801d003603bc027800313c1013e000801d13ca2bdc1d983a7133201ec4ef401d803607e40278af7003a0004140831b070a03bc58f8b2115ce247c55b407b8036026c04c8fca809f0d5400d401f87620c44004800b17a207745d5865520b5006e045800100f6006c10e80bb141626b4521804f0c4a18a4319893f003e2c3c58d83b1162e036c58280370c262adc74a8c9b186214c4242910c809f00044d6831b0176013c01b8b048117000403d801b05020c6c05d8af706fa0c1434986371416290c158808a80f7042c0e28281000201ec1be829d15ee08744a7831b01760c143498a0b0c6e2a8449f808b156e2c3c7548ba711e22c6c3328a1682170a04000807b06fa2bdc10e900f129e042c1e38001063602ec4d686271555042e293810a838b000403d80cb81de0cfa03dc001050207fc57381e51ae201ea050c48500be37ec47380cb03ed01ee18182ed005e088403d80a10fc229b459581c501ca3c8a050c30300f60bb40178221201e253c0e18c15202e403c4a781c30f060894410821d0f9e13d4110880b0c0206ec1338715052220cc17d86830cf61b5433383c3040a20dc05090b2877b0c0c5fd847708e603bc61f43af8a8617ca1c4c0591e7d03ee07d8a3a86ff0b6c411437d88f203bc4ac42419af229542ca407b95ee0b741d58e97048201ec0178367a092017a120c24106ab000c58c424180f6170c01781ff04821ccc39584cf18fe09a434d844b0685090603d85c3005e09041aa8fcb20b90d561208a8a820b04147e580e1207d0bb657b8d7115ee0bb4573859f16410bb6719802f062212142a18c4285bb3afc57b42cd8b460d52159c46f163d0ac60ad8ae6854f09ec15542a38012002c0f0846508ce3dbc0fb429580160c3a02ac02700a90a3e0338e1b19190a2e0dd81150e4e0a52138c65321ba0df47974269804e254c02a4241a11a1824214423980be1022077c26907560c6c07782390c120234138847d04823524083821b06023e1c255858f033a0754248851f0aee23bc29d8dc71f662a9a138c00b048e02341348415067909a612084b0848f003c00580548483088c11cca61011a041c56b411b855e2b9a084c21f0a31041e046810719f625c4120877901f2291a083c08d0482041c13484a50546091c12f8ae9044609c2083c24704be0904148847d0a7e126c6a4888d051635a415589150212068408d80ef07360fbc0838238851711f42558aa908fa12ac2488f87048202341f7853b050b236c5944271854e2f2a134c47d1aa202344a482690962182c43d84ee84d3252413482b9211109a6258847d095e119c6a8822321d606a427742478e7210e46fd82a28483008c077c47d155221f415184aa81bb03bc51c408d81ba12c406e8d830872123c8028467011a124c120825f06fe03741ec424181ba360c2498388847315d412387050eea1b0433c82b2837b0a141324195a2321332093c38f0329037609380dd047209c40de824104d23c5c72286b5044d09a611c80dd037a0904147827104d20a2c0934241a09e29820dec27104720374093847d0a7e126c0de82251f0e24048278240837b09c41348239024e0a3c0de828b851639bc685428b8c120a3c672868b0aee02c435441bd84e214fc24d81bd048e1ffa138c26906361b5c36d426981ba049c18d83bd0d6a09a468786da84733d6c252887d0545037606e82391eb509060de82471f7508e606e8ce509220ef4446858f08fa3e1c6a4837707f6049c13882390482088455d42718dae35e46eb82dc81bb0a44093831b0a7e146c29084a50dde09c4311828b079a03744ff428b87fe0894148849b0516088c2728f3d0e510a2e28d8367069e008c210427187f6146c25285210dde11f42ee8ddf0a0508e63458e45044e0d9c29d82b0824f0ce411c8271135a049c5214271859a0a2c11c8339063611f4336847708fa26b41388cf50926352434682a30a1a1872166c33315ed0a2e1d58b1e84e326b45828aab04e22b0a11cc3ab163e2b4c11c8377077a0ccc57b8a43075e2c6a11cc3330a1a146c29084a50dde12d457b847706ee0ce418d801b060a1a3465a8dbd0b2e188a0f4c31b044a08e4249851d1b06008c10f8c491b3a349c007900503ee0a2c82381e903fd0a2e18d8239092614746c1851b0446181410f8d271b3a047c0088c490a9e0ab4176828a8473103c18d82cd0a36401411182390546075423e90050c0a0ab4155825f08a60f6211cc239044a0c6c28e80231db218146948f0d1dae07a418d822500ba0e7404b899a859b08e4207831b027e0b320a7c26b029e08c429a84be881f) (ReplayFast.packedGroup 6 0x17c40fa81af014a22ac3908cfd110d070e0dc81170386226444f830d031d070e17181c3119602942ae88df035e17c436e41c3871e1bdc25483b4833f1dac3b187510eca17c41654173890a3be41ff83131ae20c0c29f87790852109c1e680f903620ee435c864902e60a4466a871514760b5446c4173890a35c40d2412182e61de42428e891ae203e451d8a490242092c72f86d7179505ce6b880030301050e2428e8910fa050a0b8c3a51d890176000805c81f70894410402381f6088c01140fb81de05ca011c17303d20e94820808301f60ffc0118c4902e105ce0b983a5137105ce0118225054a05ca0bec81f08821cd20b9c33f074a181410f8023044a3a646da8ed30dfa0944111848c82e31ddc3fe90990fe105ae11e81dd0b5e411a011c0230446001437e82ac82b70ab41558d11097103ee07d83a50b8503ee1d280ef145503b602f80fa815305545058d9b15ee067c75b8ab680c7093c6f440618002403c4a781c300360894110821d01da018c14883fb03fe0184054815b08be11840c481df03c242cc13b800f03ee01dc6ba82c50bc20db43da87791f76109457582db1f16238a0adc001043a09fc1fd8225221a1ec40ff82250996088400d84ad0782056c17c8bcb1f9e375c397873282b7006c000822515da269c3a08aee8153018c10e806107f607fc0548001129e0c446bb800903ba3b8c1519046815301840318001043a0884807894f0386117c24281e112a63ffa030c0630152018209fc1f7002625547ea406187f60004110900f129e070c11282ab069a01844108bcb02630fec00d8aed0a222bba030c21d03fe088411280bb095612c42c7846d08fe0c6c0fb806117962b847108a028153018c1fd81ff00020874110900f08be119405481cd080a131a054c01b044a412c056857680c70004031845f015204c414083a304b104c607680a901de018c22f84650002403c24990d90fa2123c4808c1704ce09b411081ff211607c428f8cc1005e056c00082250fc612c419e83cd0892350c08140a980c603b411080a9026204fc047831b02d61b6c82c416b80360894000882108be119480790d9129e070c3f18b6f0ef20dfc3ff413f88be44340ad4131815207fc031846508be000410e900f129e006c1128495120204c40e6904a8263131c87285a080c7018c054c281011f006c000839480c703b4000821d201e253c0e181311c1a11ac03181df03c2254c33140638442000480780a908da0004807894f03860894410813f00c612142e8826c80c7018c047413f88da006c000822508fe12c418d8a01134a2a8c0b98acc826307fc000821d0442403c4a781c31d5204c423084c718fe07dc0e6800f03c205ac09f828d0bca0dac0ad416b800208740ff846103ee002c807894f038603bc8244131844204c20adc01b044a412a098c22509560004807894f0386298411288210262006a09fc01b044a1f8c098882081db000410e8221201e253c0e188f101da0dbc3f1852c82632f2c5b740ed8002253c478846908ce0874110900f07f607fc0fb800f03c23fe2047c001136e2e0400080bb137a189c59d40018f1a023c1e080011019035e00d822504e1023e0008e0280f323b4288898680532ba40148003140500a67428029049e020c4d3864715ce2bb4571801915de11bc288808e807f01e401f822305e901e609f803f00f208941d283391296088c0028d39062a019427e8e4906da299c1ad8be512e6068c0ce80270ada0ffc2a883470f4e333c0be893480cb089400f80791e2d00fe0328225074a00fc10f8eef062a09946d08e6703fe119411781f680cb155403280ed004e089418a8ad7035a035c06e8dac81db001413680ed090a0692076c26d00ca03bc19d813e80cb04fc032807907a5019613a8225074a0cd419c838d1d42252c18a813107fe056c076802700ca35ec73f826682b70e944138e47028a07e40f982c5030211ac32f8486826309d41dd855500f20e94112801f027e0c6c19c8ea112961f8c09880ed1c8e07e43888af482630e94112850d0bd6019459c8bb71712020422c8fb9199903b608083cb1cfe099206ec3a5129502fe1d2871a80f304fc1118a6100f2043456b40bd94ba23e406e4079802e0c6c11186db067501360e2897a803f01e405e83a501da02fc00f821f0446146c290804d1cf209ac2e981ff054e145c15d84cf1b8e0afc14a404d817e01e413e401f81da02f40988333017e0c0c03c801f044a087c55e826d0e5a1f543e280a3009904c605e833700f23f0a076c0bd01de2bdc03c80d995ca290a03cc079017a03bc28d852101b22bdc58d8a170a662c6206cce97017901e605e80ef07fe0e9403c85c3104502fe07780bd803e2c7203cc2cd01d900d60b8816b00f1007e1b08a0b05e226b400c831d0a1a0cb424d836105e2080c57b801715ee2b9c1b08a0b0562290c0ad83a505e226b400c821f127a0c74159850d053a1b8437386e50c6a32d416e85971f56166c2cf85991642121400f8aab091600d476584a3017e02f41f58e890a9a2b0c58b85251272185425b8272803f2bdc2428b1907d63a2400f80d902622c3a16ec31d0a1a1162158c3a5063a0acc286834b05ba0bb418d82b108b10d2e1b08a0b05e226b400c831d0a1a0cb6196834b08b6255a1b0c361063630646da8af686c30c740fc8ab7074a)) (q (ReplayFast.packedGroup 6 0x2ee305805f1d6a362438b81e28063124c802821f030e077c0f08f5d1f790006018800107a6015e0838001006235e4164838507a900c60188d790c0e097c67d8c9f033234c489240318a96041c01880bb0856015a05dc02504be1524131824500020fec8148ddf03f20164164814f0722071c1c381a701bd00c6746810700460d148878b188003000405b825f0a96098c1fd8101013a02540fc803101e6004421b8925079616142f2874709a6180c2388cf28063000401181071af2033c05d80b70a92098c01880d10b964222068c001013a02dc13181010a9205d420d8603073a004406883bf0e5e084c385819681a302dc2a4800104be16bc01885b502ea0a1c48a8023020e35e406780bb1d1a0d144f68766819f000405b825f0a92098c01280d10202033c018814e819f00940798beb0076180c3a34001816e000430380e904be098c06785af020a24541558cfb00020f3406780b704be098c07486070b5e041448a8e8d020e14fc01188210bf20c843bb864f0fc904160b582110b4d033e05b854907f6000430381f9004605442e084650dae097c0ad80cc81770e148874001800202dc0be80d704be15242a58023019a06d448a81230176083c0ec8535020a11ac0a980cf069e412c84441b58556000605b83fb03f203a4746854b020e0a8410d81dd036a00041cc8d0a8003008c04183ff0e5e1c2c8258000836b0fec15082c90046177c2f28ddf0ac61084269834f20960e14190876682fb02dc12f817c816f02dc0be814101ae14c411f81f90f7e048c1798969079505f62c481f9058502de01180b702fa0332076c67301d906be126885c82fb02dc0be80d71c3203a44a882a9122a21e45d5853b12d102de0be80d71c3202da0bec14102fa02de10d80b682fb008c15483fb02822454066887906f210e44b4801103c10006000817c8157000405541138002044a05cc001017106160008184834b00042e7419f80020fd20cbc00105ad061e00082c682e70004361406f800201ba0a0c001028105a600084e882cf0004129416580022a3a0a7c00107e50536000819680af000402b4033800200ca099c001105904c60008f16812f000404b411f80023a9a08ec0011a71045600090e6820b00042e240fd80022a6a07dc0011b4903c60008ff081d3000474c40d780023b5a04fc001013d03360008226817700040e840a780021cd204dc0010e850266000875a80f700043b0407980021d22030c0010ea10106000876a80371d94000c07b0002427402082910442417c00d82250002412c11080d7013220840308083100e1dfc41b860102d21f7405382ef0efe020c0fc8165029a1fe2030c2210b2e0004870401d856e1de2000c0d7044a20840fc8041044200040e680cd0d1e0aac1568713201641a40a78107179603c2000c2210082026c0308d7d0baa175c475804107f6007403c800306fa03ec18d8ae10002269c05d875680f300740308d7d0baa175c367807901d203ee02082ad0556210c5e5401d819a0184475800301f61b3c00e40fb839a0104000833f0d1e041c7ff4079844a01e441040f182620102030c0fb00c21ffa074c01b0002269c1978aec80c30ffc020829101d21de4078818705b61a0c32880610106059a074c779116603a4078c2ad008103a602080e9084e2f2c075ccd70e2903a60208061010606d41ff82911fae1a0c328816681af0104110809b80c20ab203cc3ed00f201ec049cfa50ef101e603c88c680f7010404d809310bd01e603d80790e2601041108df3071101ee03c87131af21ea4303804104420a4400d822507a2228c460860101f203f42b082f710ba045444980a7110a1624194407991860104110829100f6006a020c041044201e418d8fd3044201e418d804101ad01e603c801b044a01048254093800214f2047cca721a901e65308ad7011e2984049807901d201041e940e98002403c02089011f8e246449d80ad84962b6203cc079011e29840498041000202640568901070a179408e8333011a10a40828a5c815b298402086be8127000404d865a811f2984002817b00c2010403c808f115e00143bc828107be19ec33a867f0e0219c4322859700022b5c145800311120b3c19582291796226c4d38b7116ca289415a408f800a19ba03dc0eb085901e67978fd30083000411080410132026c03c838501de41241f84079844a12c403c83a9078101e6112821d00f2010404c809300f6026c110801b1e5e023c174870907260c5a047c22509622084020801b03fa08847978b6f01362c4c7e74041803600041128f3f06e6023c03c80012166062422f821d129e010411083c71aee41dc074408f80f20004859818908ca117c80781cd043a253c2d0875d00822eac1e28221011e0f1c1a184491aee02b478e80e994c21a6451c40ad9aee25cc188800d02f629542a7407981d208843f1807901e2023a03cc22101d21f8c1128821039a006c04c809b023e02b40fc81fd0d1e28e41e4904904ca03bc3358c0700f1047e112801b06e603c618d86db15ad03a6110827501d2175c72d864107a903a60008289051a047c07480f0824312146b881a5090a1534090855102e6209c43e8e8907fe19ac00580031cda35c4181853f05221d4c38886e3124a050c64081c908920d643cb85dd06d204cc278819f0372070c46c88971192) (ReplayFast.packedGroup 6 0x56a01fc109068900b600f802b00ba00b405a803e805b0174024402b8056007402e809b005a01cc0168433005500b604d8017005602fc04d802b003a01743068de91e5e00b204dc223055a00241d281ff1d1603ac18c40739d061bfa01fc223012e2694797881906ea029a016c097134900ae0048c9b046d00a61f389a680471ffc05387cb01463402004c009004600fc164402382520022008c3390321002604d802d001200a41d280bb06790026016809b001200c401180110446401476c8107055a0aac135822f04f6145c2ca81511e122f2a008c3d9001300240398f208013087c111802d005610cc00f82b9005a00ac04d827f0a2e07e429084931122349c13b8d9d002200240838023203a327c66e830f17f2066416080b08057088c01540739e1a00b2015c09b055a0aac016810700e63f74117826b005607e4556835e80e700b404d82ad1cf20aac039801f0046034c802810704f6097428b89c1215232a41f183da81a7041c1568e79052209ac048814d130901ce04d802d020e008c305901d193e337478681990336401415582ad069a01cc1358bc91e4202c61578b2c80e7041c13d851713820f8c5e58b2c805b00a41c28406805300a46da801d02b6000c2e440298136088c1558023005a03a411181a500e600a453682151829026e1118a610162087c37f80dd0136146c29080ef1b3a297400888d501a62b5a04dc0dd00460e9408184870135040e37f89b715960374111821f00462aa42a881df0cc60cfc1a440dd8dfe087c011802b026e040c554855103be0784130800f01ba353209bc03115ad040e37f8223043e07e4081818903c20c9c4a9410395961bfc0118467092a125c09b801103b6074c362879f0f7e040c01184230c16041209bc02b03ba1c1c04a839f1fba2f2a04dcadf0306229203dc09b19b201ea09ac3770155037e78580cc8163000c56b407981de3a14026406780ce151403c40678a8a2172025c5f10aba1d34070818d0b4a1aec28785708093005c37f400789ea028c17381c11e8202c4425851501be1b3436c80490096199c6848207097a019c003813b026a3a72003c64b0c3e241c003865c826b028c09b813506c9056e098801e82a728440664151812e269a0a5c0971335051e04e82bc80670e940194031874a00c20a1c01f0199046620c81468227343c056410d874a2aca043c08719c504161d2852282030e9480c40ff87f6052a07dc3a51d8d03ce056837080a3014405340f1815a41aa073c469045903862f8818e804f34f401340df870618ec5f740db874a03340fd8a1080f301e41c0886c81a329746998102811302241d283ab06e5033e078819e811307f4067803d01a20eac04480db01be2af442e40df87563b740c081ca81b7033c1fd80db0806023412789c681b7034406d815d03021dba06dc0891dba0eac6cd8af701a2009c06d40d181be02241fd83ab05be100c12480d081bf02b4044805f074a35e40e48903164503461d284b11bd21f52044c0cf075603441fd83d51a1e037c5694027804e022206fccb3108d03461fd8c71074a135441087d900f21c3c3ee40cf815a0fec06880cf0c1e0bd2068c3fb015a073c17a40cf993e02b2063c1d9019902c61c18c21088d02b61d583d9074a02c408981fd03f63b1c05683fb030e400a058c3a5049e02c41918f21007102c61d283ab221e02b41fd9002815b07f41d283ab221e05c404385b914162f540b08c328113022457b40559c8a412a026c04d15ed009e077810d066e25f200ec3a5004e015400e8a9715fd015600e8027074a2a5c5454027804e015400e822300b20cf2047c4a7094a2d8a02ac01d074a009c11182ab020e39e438f843314ce068c0ce81a911ee115c15f834f00aa410420f405582fe0a12013cb09003b0e9400e80bb0d6900761d284fd0a4617bc54b901912961eac01380550e3e299c1a381a902860ec4530800302da005c15682ab1eae3a2c5e58779011e007202ac3a5152e40644a584fd0f560d1c6818a6700b200fc49d8a610159009e01380550c0a182c30690e0804f031c01380b111ea01fc0b4402780aa183430583a509fa0bbc85e8973019e009c01780d10062340a068c4fd05de42f402a860d07ad033e27e82ef217a0154306860b0bae39c41a383d6818f0154306860b0bae13f417790250056005407d80e101ce03fc1e580c680ab0e9410f84fd0a46129c25280cf00aa39e438f8a67036605a405884d1042d01561d284fd0a4600c417780550679033e1d284fd0a4600c41778055005e0cf205dc08d094e129401880bb0f5e033c1e983bf04d640c42c58516819f1ebc05d808d00620f344d040bb8f5e3634150864120b500c6046801f0a1a3264086803106361294253822301760ab4155824504ba09bc06785210a36037c82d843d08f2034407980c1063e0e2c35686af0cd21bac1158b0119762c0a079ca15140a0e9c50640d1935226d41d389ae819f024406b8f788177148401884a5094e043464c86ff0176088c06780df01a102ee05d84f881bf039c299835081a321e479640cf86361b6c1e94031844600c4156825d05560f541ec89e30246124c0c480cf0c623852067c031055a09744f1852112a6087c12840bba19e13fc08c828312863ad40f04031821a326437f8493011a0f541ec80bb006200ac1b381771c29))) (q (q (ReplayFast.packedGroup 6 0x11540068001006a118c1fb40359bf641fc05a808e805b008c1e6800d1af2181c22a8699082e0ffc00480279af2017c52787790c0e16f42bd854510d2219c09c8126804b003401282ad011a008c1e6860708aa105c0108009001a35e448b808d1d0a017c3bc804900fa0e5c4cd843b00f21f5c06082d100c100966bc8034804700346bc805f0c0e115434c8417004602345278e83101a3b6403380270099008e0068d7900be1a64010880d035601bc0a4402180ba004467d800d00b225cc0104009875613b400680890c0e0fec089802308aa0674016819b033235e40fd8d25004a139c06d84750eba033c07683810011009638e836c804725cc07f400d801a0fec089802314c203fa011c00d0756181c01283fb0226036c3a582eb04da099c2df80b101ca31ba006c00d004616bc6bc87790c0e06c401d87ff0a7e0a7c422855909f6394400e403b9af21de429f88fb013217e432787e6807300ec3bc4023801a35e43bc83ff0c0e1ccc2de85850b0600e40c2802300771ffc5e58162804723ec687802303fd00e66bc877901f2181c2de85830b0a1ccc1358a3b179623ec687802318de035c0ff4023827e086c155400d8046181c6bc86d720c211540cd819d1bae170c00683cd1e661de45e580f9147635c41318a61096500362a585c119d60f54006857700f61de45e580f914762f5c73583a0801b0c4c1858d451dea0034358402580f600e2011c4170c0e161c2df80530b81008656b8011802200fc01080511c8a022a010c03d00220cd419c8047052201641c8803f01320bf41e686d700b617e40538051103606e47228ca11d7a14fc2a187d7090e09ac41182a10f821262008c0110132016414883350672011c05381b904361f2c00380a3103e03241e686390a5e206a008c62f007a00440108023048602ac2e14023808e008c3048b851a1e03c2011c0011a1e0c040ce83690045008619a8af7007a0ef40088a0b00420c6c18286930c6e343c0124035916e05ea012c02500b610a430b8178804b04741238a0b004a05540e3856d1d221a7c53f8f2718490096134824b0ef203e4543402380e6207c0538ed1103100460118335007e0f34008802502ce091c08e803b013e1b5c01a8a610179004600886d700b100ee01282470d3a027c01d860280730eac0158063007207f40fd802b00c602a40fd802b00c60fec0568d0f009e046c2408d190a9900b61fd80ad1a1e022472281428047008c02e8b19005a010440f8083008e03140534041879a047447c402d80462c640018af700ba22a409a82048047008c06c802316420eb450b8bc91635008e1aa8af6803f1ffc020802303760a7c00f88d100da32b424d8341079a20ba00fc431105d005e722801c801300b404d4001802e16d400f8087000203bc0048e8d01fa035c2bc8de9067e0c940fc87bf1c3206ba004c5b9002e007c1f08001001237ec1ab8057064a01d41ec87bc80eb0f3c58c4057803e00041f480571a6214c42a98485002e0f8407780750676416c08e8c7880eb14c41fb40578b72000400481ff1bf616741ab400980fe07fa000c0ef00ae16d400f8087001203f4000826501ae3a341f0801700ea07e48538879079e1faa03ac5b5003e021c00485791d1a0cfa02bc5b5003e021c00485791d1a005c19281310e160d3c0ea833e8013007c2da85b903fe326c385836d1c8a16740ce8e9504be339c004401f8176005c00f8421028203f40008264803f37ec18c85b919c207fa00bc0bf00ae343c20b83191af216d467980fd00ea03a467085e908ca37ec00b801e80af105c05f80571bf6338205fc417017716e42ed40098012037a033c00900cd02c600480c680ab002402a409b8012103204cc0091041023e0048194811700240b9407b80120dca039c0090f4101b60048c6480cb002409940518012047a024c009111900fe0048114806300242c7402d80121cfa015c0090961008e00488e4803f00240a9401d8012033200bc1bd03c5004601282c902de053a004c223003a1de400f80230392182c0088017052200241d287ff037617f417d812d0cfe03d43228a55025e043c082810d1b2207fa011cd790392182c00880971e123d7c08284f110462074070881a803b088c00e8017052200243ff821f0056008c04b402b8ffe005c14885fd01f204b2011c02303ca05a2011c35d004601ec67783de80471f2c1ef8cef18ad007601182230056007410f8840805700444068819014e014408082568047004400b82910402088c01580970046206408083248057007440c40118062129c00f8017005a115c0cc802b094a004480e851b0a4233ec1558e29052628cc2e48107011e109a008c011002e00c401681070115004600f8017006200b40088e97067900c600f8521002e0a44015805d009200c445d8cdd19f6327c0b2877905561ffc0ce809711ea38a401f40499d06088c004809700923b64802805d003e005c08382ab132601940ce8dbf07aa15ac0a5851701f20f8c120877880cb017400b80971326012400f85210a36041c0a580f900da0352024c05d002e041c7418097021500fe1708f21013222f445f8793022e055a00fc01f00e60c92016c3a50175005e111802d002e00740324017802e00b4024803f14c20cfc252808d0062026c30588d514ba146c0c4844b01a9026e0168073803a) (ReplayFast.packedGroup 5 0x3bc201400380260eac3eb8003049207fc0168c710142003c02a4005802a001402f401580020ddc15682a907a60bfc09180f28027017c75f805d0fae004c37a801b07f600ac04889c70b8600540a8401b8056017400286f50fae271c40b91170a8e2b7a009c0130dea006c002818b1e92218c56f401b803603940bb80c305e6007c318820b003a0bfc1ec8d8920623a1a00fc2790551006e3eb805d012e00a200ac81705b20b4c4498dcd0ffd001e04c80a7000e1f2a009c31b00ba00ac101400b801600ec01983ab03fe003e10d800b041608240078013005e0c1c01381b7055a0aac11988cc80273914104800f03d6082c0f6830304360f3400880010026009c02882ed212d004e00082ad05562ab40228015046225b460a805115cd003e00081208017086c3ff8e4500620124199808d075600cc1e680110002002c53080390376072400f8023072e003c1ff8013028e1f5c452823b0035004e10d8f611c8a004c0288c8680270ab40618a771bce07b45568e22801f03441568035028e057a005c00106a60d5c005800f00260e6c01e83f9007217546c4403d8002106401cca610ffe1de47c89096806700cc046803c80670104019821b079a000404a809d14c200e404881770102425a020c21b00060f3400080d71ef2009c15682ab04d63d5c6a18c150fd100f6001803b80220cfa01cc011004e3ffc15682ab155a09ac11880af1c4500d6156803510aa3ffa01bc4f30d4d00d67b0801c805b099c600402784aa09b43eb4025839205143818e37061207ac11a85e1004a382c10c804309ba21d407d81fe804b02cc43a8a7680471b4420c8330804300042a88238803306fc34186ab1b0a12ec00c8363006e029414781e70d8e044422e8084801b0004485400991f60004411881d014e02643f385f10afa06e402582e50abe128414b881b101a196421884f3103100063038001193e06640068d7920c20ffc67d8973007201dc0bd40019af2000400680030ef200840048025039e1b5c80883ff01f2008c1e680cb004d0096000800d001235e43bc81b10ffe035c62f80f912e628e43c9867f00fa03dc3228bcb19aa1ccc05b8866800300340008d7900be1de407c81cf12e6102a00dc01b11a60a6c43440018002181c22a841707fe00240068d790d32008c1e68027004635e43bc81b1001a181c22a8699021e0ffc010853f011a009468782910256190c35b83b906060cfa012c05f034225cc01c80e3147209e469840018c0e115420b83ff1af21de4006869900be008c1e6802d0a7e00043ff80f710d20edc4334001804600b40128d0f001a0084154821b000219dc19f40018c0e)) (q (ReplayFast.packedGroup 4 0x4c1d780251809002e00580051e0a0042009c7ff01323efc34086f30d061aac31e867b053e06ec33a80990ffe180440c90ef0fe602942798d8506f600dc28988fd0e1a01a425d849f0032156c09e86208017026400287ff0022004c0aa800b079a1f2c035881a802702643ff83dd10190046000882301261ffa007c7ff01320f740028001102e425c1e68f4f0359001e01f8007103d00060078001007e004410d80068023000440f400f8002001601f90888007017c00189a30006024400983ab003a07fc0e38005001e00bc12480b9138a1cdc2ce400f80060aa40028091003a239c17f8013075607fc75a83d3024621e4007891501ce08f469e85931b8d003e001809100260eac0ff8011002900160018091003a071c00983ab03fe0ddc00887d7079a3204002800f04b60056106833e801f0ff43eb400580260eac00181ff06320aa41bb80050022003c0178249017202d43db400f949607fc18c8eb50fae0cfc1e388a5041a1edc40d8af100ca0e3c56240038026000c005808a8007000c009800500be00443eb800f003a071c2a88c69067e01247408193028a0f1448d400f800a15443eb801300be000c10d87ff00aa003c1d580f5090e31a4072801503fe3d840f781eb0b56436408782990ac2026200ac1f910ea01c409281d6801f) (ReplayFast.packedGroup 2 0x1000a086c0034001800a000c47d8001001a002400580990bf2193c3f64009800a0034001877902320022001c005000200840ac88a51c0a293c0018cfa80173e8c3f34005814e007400880050016003c20c80990ffe3efc33e86df0002080400b881d00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26086 : (runProg 6 (evenMask 217) (s26086,get4 s26086 0) p26086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have u60 := (R (R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102) u124 124)
  have u44 := (R u60 (R u42 (R u12 Z2258 12) 42) 60)
  have good : Claims4 f s26086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5260 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R (R Z6905 u18 18) u82 82),Z1129,Z1129⟩,⟨(R u42 Z2349 42),Z7755,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3273 63)⟩,⟨⟨Z244,Z5603,Z244,Z244⟩,⟨Z1377,(R (R Z7138 u99 99) u104 104),Z1377,Z1377⟩,(R u113 Z2572 113),Z3617⟩,⟨⟨Z502,Z6007,Z502,Z502⟩,⟨(R Z1655 u94 94),(R (R Z7255 u18 18) u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z2846 127),Z3860⟩,⟨⟨(R Z722 u94 94),Z6663,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2049,Z7650,Z2049,Z2049⟩,(R u63 Z3140 63),(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6977 u44 44),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z7788 u44 44) u99 99),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3326⟩,⟨⟨Z300,Z5704,Z300,Z300⟩,⟨Z1421,Z7171,Z1421,Z1421⟩,(R u60 Z2664 60),Z3661⟩,⟨⟨(R u79 Z556 79),Z6155,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1822,(R (R (R Z7277 u18 18) u82 82) u104 104),Z1822,Z1822⟩,(R u88 Z2903 88),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 Z747 79),Z6747,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z2141 42),(R Z7672 u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3196,Z5138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5473 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u81 81),(R (R Z7045 u18 18) u82 82),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2476 u44 44),(R Z7831 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3432⟩,⟨⟨Z366,(R (R Z5756 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1494 u94 94),(R (R (R Z7216 u18 18) u82 82) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2727 113),Z3722⟩,⟨⟨(R u79 Z645 79),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1868 u99 99),Z7387,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u60 (R u42 Z2968 42) 60),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R (R Z6830 u94 94) u99 99),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2219,(R (R Z7688 u94 94) u99 99),Z2219,Z2219⟩,(R Z3227 u94 94),Z5178⟩⟩,⟨⟨⟨Z194,Z5548,Z194,Z194⟩,⟨Z1324,Z7112,Z1324,Z1324⟩,(R u113 Z2526 113),Z3517⟩,⟨⟨(R u65 Z434 65),(R (R Z5811 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2779 u22 22) u38 38),Z3793⟩,⟨⟨Z691,(R Z6466 u104 104),Z691,Z691⟩,⟨Z2001,(R Z7612 u104 104),Z2001,Z2001⟩,(R u63 Z3037 63),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z6864 u44 44) u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2326,(R Z7720 u94 94),Z2326,Z2326⟩,(R u127 Z3254 127),(R (R Z5234 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5265 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1156 88),(R (R Z6909 u18 18) u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2355 42),(R Z7761 u44 44),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5621 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1389,(R Z7155 u104 104),Z1389,Z1389⟩,(R u49 Z2597 49),Z3632⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6035 u18 18) u82 82),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R (R Z7260 u18 18) u44 44) u82 82) u99 99),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,(R u127 Z2852 127),Z3866⟩,⟨⟨(R u15 Z728 15),(R Z6683 u44 44),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2053 u38 38),(R Z7656 u99 99),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u127 Z3154 127),Z5105⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5288 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,Z6995,Z1235,Z1235⟩,⟨(R (R Z2400 u102 102) u106 106),Z7806,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3353⟩,⟨⟨(R u79 Z328 79),(R (R Z5717 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z7180 u18 18) u82 82),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R Z2694 u124 124),Z3684⟩,⟨⟨(R u12 Z586 12),(R (R Z6174 u18 18) u82 82),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1830,(R (R (R Z7283 u18 18) u44 44) u82 82),Z1830,Z1830⟩,(R u49 Z2932 49),Z4758⟩,⟨⟨(R u79 Z751 79),(R (R Z6754 u18 18) u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2145 42),Z7676,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3200,(R (R Z5148 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5512 u38 38) u102 102),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1291,(R (R Z7049 u18 18) u82 82),Z1291,Z1291⟩,⟨Z2492,(R Z7835 u44 44),Z2492,Z2492⟩,Z3439⟩,⟨⟨(R Z378 u24 24),(R (R Z5790 u38 38) u102 102),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1499,(R (R Z7226 u18 18) u82 82),Z1499,Z1499⟩,(R u113 Z2738 113),Z3746⟩,⟨⟨(R u79 Z656 79),(R (R (R Z6216 u18 18) u44 44) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z7431,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2998,(R (R Z4817 u38 38) u102 102)⟩,⟨⟨(R u79 Z788 79),(R Z6841 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2240 u99 99),(R Z7694 u94 94),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u63 Z3233 63),(R (R Z5211 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5554 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1337 u94 94),Z7116,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2534 113),Z3553⟩,⟨⟨(R u65 Z446 65),Z5831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z7243 u18 18) u44 44) u82 82) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u86 Z2792 86),Z3810⟩,⟨⟨Z697,(R Z6495 u94 94),Z697,Z697⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z7637 u94 94),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,(R u127 Z3062 127),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6872,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2330,(R (R Z7726 u44 44) u94 94),Z2330,Z2330⟩,(R u127 Z3260 127),(R (R Z5241 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5271 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),(R (R Z6914 u18 18) u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2364,Z7767,Z2364,Z2364⟩,(R Z3316 u124 124)⟩,⟨⟨Z275,Z5659,Z275,Z275⟩,⟨Z1394,Z7160,Z1394,Z1394⟩,(R u113 Z2622 113),Z3639⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z6087,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z7267 u18 18) u44 44) u82 82),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,Z2871,Z3876⟩,⟨⟨(R u15 Z734 15),Z6730,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u42 Z2090 42),(R Z7662 u44 44),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u127 Z3165 127),Z5114⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5303 u20 20) u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1264,(R Z7018 u104 104),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7822 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3373⟩,⟨⟨(R u79 Z341 79),(R (R Z5722 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,(R (R (R Z7191 u18 18) u82 82) u94 94),Z1452,Z1452⟩,(R (R Z2698 u84 84) u124 124),Z3691⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z6194 u18 18) u82 82),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R Z1844 u44 44),(R (R Z7289 u18 18) u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2947 113),(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R Z6759 u18 18) u44 44) u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u42 Z2155 42),(R Z7680 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3211,(R (R Z5157 u38 38) u102 102)⟩⟩,⟨⟨⟨Z174,Z5528,Z174,Z174⟩,⟨Z1298,Z7058,Z1298,Z1298⟩,⟨(R Z2502 u104 104),Z7841,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3456⟩,⟨⟨(R u88 Z391 88),(R (R Z5795 u38 38) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1506,(R (R Z7230 u18 18) u82 82),Z1506,Z1506⟩,(R u113 Z2745 113),Z3760⟩,⟨⟨(R u79 Z660 79),(R (R Z6223 u18 18) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z7476,Z1912,Z1912⟩,(R (R Z3014 u106 106) u124 124),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R Z810 u76 76),Z6847,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7707 u44 44) u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3242 63),(R (R Z5222 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5577,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,(R (R Z7123 u44 44) u94 94),Z1343,Z1343⟩,(R u49 Z2543 49),Z3575⟩,⟨⟨(R u65 Z452 65),Z5915,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,(R (R (R Z7247 u18 18) u82 82) u94 94),Z1606,Z1606⟩,Z2806,Z3817⟩,⟨⟨Z708,Z6559,Z708,Z708⟩,⟨Z2035,(R Z7641 u94 94),Z2035,Z2035⟩,(R u60 (R Z3092 u44 44) 60),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u86 Z1057 86),Z6882,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2340,(R Z7740 u99 99),Z2340,Z2340⟩,(R u63 (R u60 Z3265 60) 63),(R (R Z5248 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z6926,Z1181,Z1181⟩,⟨Z2378,(R (R Z7779 u99 99) u104 104),Z2378,Z2378⟩,Z3320⟩,⟨⟨(R u86 Z285 86),(R (R Z5675 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u12 Z1406 12),(R Z7165 u44 44),(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R Z2645 u99 99),Z3645⟩,⟨⟨(R u15 Z531 15),(R (R Z6103 u18 18) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1789 u33 33),(R (R (R (R Z7273 u18 18) u44 44) u82 82) u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u88 Z2889 88),Z3881⟩,⟨⟨(R u79 Z742 79),(R Z6741 u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7668 u44 44) u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3186,Z5128⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5311 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1280,(R (R Z7041 u18 18) u82 82),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7827 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨Z349,Z5747,Z349,Z349⟩,⟨Z1490,(R (R Z7196 u18 18) u82 82),Z1490,Z1490⟩,(R u49 Z2705 49),Z3715⟩,⟨⟨(R u15 Z622 15),(R (R Z6202 u18 18) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1864,Z7339,Z1864,Z1864⟩,(R u113 Z2956 113),(R (R Z4778 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6822 u104 104),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R u42 Z2162 42) u44 44),Z7684,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,Z3220,(R (R Z5162 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5538,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,(R Z7096 u94 94),Z1307,Z1307⟩,⟨(R u49 Z2510 49),Z7850,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3467⟩,⟨⟨(R u1 Z414 1),(R (R Z5806 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R (R Z7234 u18 18) u82 82),Z1513,Z1513⟩,(R Z2775 u22 22),Z3764⟩,⟨⟨Z679,(R (R Z6231 u18 18) u82 82),Z679,Z679⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7573 u44 44),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z3018,Z4858⟩,⟨⟨Z961,(R Z6853 u99 99),Z961,Z961⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z7715 u94 94) u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u127 Z3250 127),(R (R Z5227 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5587,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z7132 u44 44),Z1370,Z1370⟩,(R u49 Z2549 49),Z3613⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5962 u18 18) u82 82),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R Z1630 u24 24),(R (R Z7251 u18 18) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2834 127),Z3831⟩,⟨⟨(R Z718 u94 94),(R Z6591 u99 99),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2039,Z7646,Z2039,Z2039⟩,(R u60 (R Z3097 u44 44) 60),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6894 u104 104),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2344,(R Z7751 u104 104),Z2344,Z2344⟩,(R u63 (R u60 Z3269 60) 63),(R (R Z5254 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5262 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,(R (R (R Z6906 u18 18) u82 82) u94 94),Z1141,Z1141⟩,⟨Z2351,Z7758,Z2351,Z2351⟩,(R u63 Z3274 63)⟩,⟨⟨Z247,Z5607,Z247,Z247⟩,⟨Z1381,(R Z7152 u104 104),Z1381,Z1381⟩,(R u113 Z2573 113),Z3618⟩,⟨⟨(R Z506 u76 76),Z6015,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1712,(R (R Z7256 u18 18) u82 82),Z1712,Z1712⟩,(R u127 Z2847 127),Z3861⟩,⟨⟨(R Z723 u94 94),Z6667,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2050,Z7651,Z2050,Z2050⟩,(R u127 Z3151 127),(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z6979,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2397 u106 106),(R Z7795 u99 99),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3328⟩,⟨⟨(R u15 Z308 15),(R (R Z5708 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z7176 u18 18) u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R Z2670 u20 20),Z3663⟩,⟨⟨(R u79 Z557 79),Z6159,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1824,(R (R (R Z7278 u18 18) u44 44) u82 82),Z1824,Z1824⟩,(R Z2906 u104 104),Z4754⟩,⟨⟨(R u79 Z748 79),(R (R Z6751 u18 18) u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2142 42),(R Z7673 u44 44),(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3197,(R (R Z5139 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5477 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1287 u81 81),(R (R (R Z7046 u18 18) u82 82) u104 104),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2477 u44 44),(R Z7832 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3433⟩,⟨⟨(R Z374 u24 24),(R (R Z5757 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1495 u94 94),(R (R (R Z7220 u18 18) u82 82) u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2731 113),Z3733⟩,⟨⟨(R u79 Z646 79),(R (R Z6210 u18 18) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1869 u99 99) u104 104),Z7424,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u60 (R u42 Z2977 42) 60),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u15 Z768 15),(R (R Z6832 u94 94) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2236 u99 99),(R (R Z7690 u94 94) u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3228 u94 94),Z5189⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R Z7113 u44 44),Z1330,Z1330⟩,(R u113 Z2527 113),Z3521⟩,⟨⟨(R u65 Z437 65),(R (R Z5813 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z7239 u18 18) u82 82) u94 94) u99 99),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2781,Z3794⟩,⟨⟨Z694,(R Z6467 u104 104),Z694,Z694⟩,⟨Z2002,(R Z7614 u104 104),Z2002,Z2002⟩,(R u127 Z3056 127),(R (R Z4870 u38 38) u102 102)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6866 u104 104),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2327,(R Z7722 u94 94),Z2327,Z2327⟩,(R u127 Z3256 127),(R (R Z5236 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5267 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2358,(R Z7762 u44 44),Z2358,Z2358⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5640,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1390,(R Z7157 u104 104),Z1390,Z1390⟩,(R u49 Z2598 49),Z3633⟩,⟨⟨(R Z510 u106 106),Z6063,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z7262 u18 18) u82 82) u99 99),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,Z2855,Z3868⟩,⟨⟨(R u15 Z730 15),Z6691,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2056 u38 38),(R Z7657 u99 99),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u127 Z3162 127),(R (R Z5106 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5289 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1259 u17 17),Z7000,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2401,(R (R Z7818 u44 44) u104 104),Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u79 Z331 79),(R (R Z5719 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z7181 u18 18) u82 82) u104 104),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R (R Z2695 u84 84) u124 124),Z3686⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z6182 u18 18) u82 82),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1831,(R (R (R Z7284 u18 18) u44 44) u82 82),Z1831,Z1831⟩,(R u113 Z2940 113),Z4767⟩,⟨⟨(R u79 Z754 79),(R (R (R Z6755 u18 18) u82 82) u99 99),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2146 42),Z7677,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3201,Z5149⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5518,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1292,(R (R Z7050 u18 18) u82 82),Z1292,Z1292⟩,⟨Z2493,(R Z7836 u44 44),Z2493,Z2493⟩,Z3445⟩,⟨⟨(R Z379 u24 24),(R (R Z5791 u38 38) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1501,(R (R (R Z7227 u18 18) u82 82) u94 94),Z1501,Z1501⟩,(R u113 Z2739 113),Z3756⟩,⟨⟨(R u79 Z657 79),(R (R Z6218 u18 18) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7432,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z3009,Z4820⟩,⟨⟨(R u79 Z792 79),Z6842,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2241 u99 99),(R Z7696 u94 94),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 Z3235 63),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5555 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z7117,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3557⟩,⟨⟨(R u65 Z447 65),Z5853,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7244 u18 18) u82 82) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u86 Z2794 86),Z3811⟩,⟨⟨Z702,(R Z6535 u99 99),Z702,Z702⟩,⟨(R Z2027 u104 104),(R (R Z7638 u44 44) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3063 127),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u86 Z1051 86),Z6873,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2331,(R (R Z7734 u99 99) u104 104),Z2331,Z2331⟩,(R u127 Z3261 127),(R (R Z5243 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5273 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1165 88),(R (R Z6915 u18 18) u82 82),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2367 42),(R Z7775 u99 99),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3317⟩,⟨⟨(R u86 Z276 86),(R (R Z5663 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u12 Z1400 12),Z7162,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u113 Z2624 113),Z3641⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z6091,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1786 u33 33),(R (R Z7269 u18 18) u82 82),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R Z2883 u24 24),Z3878⟩,⟨⟨(R u15 Z735 15),(R (R Z6731 u18 18) u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2121,Z7663,Z2121,Z2121⟩,(R u127 Z3166 127),Z5116⟩⟩,⟨⟨⟨Z88,(R (R Z5306 u20 20) u84 84),Z88,Z88⟩,⟨Z1265,Z7026,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7823 u44 44) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u79 Z343 79),(R (R Z5724 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1467,(R (R Z7192 u18 18) u82 82),Z1467,Z1467⟩,(R (R Z2699 u84 84) u124 124),Z3696⟩,⟨⟨Z618,(R (R Z6195 u18 18) u82 82),Z618,Z618⟩,⟨Z1858,(R (R Z7290 u18 18) u82 82),Z1858,Z1858⟩,(R u113 Z2952 113),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R Z6761 u18 18) u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2156 42),(R Z7681 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3214,(R (R Z5159 u38 38) u102 102)⟩⟩,⟨⟨⟨Z180,Z5531,Z180,Z180⟩,⟨Z1300,Z7062,Z1300,Z1300⟩,⟨Z2503,(R Z7845 u44 44),Z2503,Z2503⟩,Z3458⟩,⟨⟨(R u88 Z393 88),(R (R Z5802 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1507,(R (R (R Z7231 u18 18) u82 82) u104 104),Z1507,Z1507⟩,Z2750,Z3761⟩,⟨⟨Z669,(R (R Z6226 u18 18) u82 82),Z669,Z669⟩,⟨(R (R Z1918 u97 97) u102 102),Z7477,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R (R Z3015 u106 106) u124 124),Z4848⟩,⟨⟨Z917,(R (R Z6849 u99 99) u104 104),Z917,Z917⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7712 u94 94) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R u63 Z3247 63),(R (R Z5224 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5580,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z7127 u94 94),Z1356,Z1356⟩,(R u49 Z2544 49),Z3578⟩,⟨⟨Z455,Z5931,Z455,Z455⟩,⟨(R Z1627 u24 24),(R (R (R Z7248 u18 18) u82 82) u99 99),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z2814 63),Z3823⟩,⟨⟨Z710,(R Z6579 u99 99),Z710,Z710⟩,⟨Z2036,(R Z7642 u94 94),Z2036,Z2036⟩,(R u60 (R Z3094 u44 44) 60),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u86 Z1058 86),Z6883,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2341,(R Z7748 u104 104),Z2341,Z2341⟩,(R u63 Z3266 63),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z6973 u99 99),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2384,(R (R Z7781 u99 99) u104 104),Z2384,Z2384⟩,Z3321⟩,⟨⟨(R u86 Z287 86),(R (R Z5676 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u60 Z1407 60),(R Z7166 u44 44),(R u60 Z1407 60),(R u60 Z1407 60)⟩,Z2647,Z3649⟩,⟨⟨(R u79 Z550 79),(R Z6135 u99 99),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1818,(R (R (R Z7274 u18 18) u82 82) u104 104),Z1818,Z1818⟩,(R u88 Z2892 88),Z3882⟩,⟨⟨(R u79 Z743 79),Z6742,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7669 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3192,(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5420,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1282 u81 81),(R (R (R Z7042 u18 18) u82 82) u94 94),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7828 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨Z353,Z5749,Z353,Z353⟩,⟨Z1491,(R (R (R Z7197 u18 18) u44 44) u82 82),Z1491,Z1491⟩,(R u49 Z2706 49),Z3716⟩,⟨⟨(R u15 Z630 15),(R (R Z6203 u18 18) u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1865 u99 99) u104 104),Z7341,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u113 Z2958 113),(R (R Z4779 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6826,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2189,Z7685,Z2189,Z2189⟩,Z3224,(R (R Z5164 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5539,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1311,(R Z7107 u94 94),Z1311,Z1311⟩,⟨(R u49 Z2514 49),Z7852,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3498⟩,⟨⟨(R u1 Z415 1),(R (R Z5807 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,(R (R Z7235 u18 18) u82 82),Z1516,Z1516⟩,(R (R Z2776 u22 22) u38 38),Z3765⟩,⟨⟨Z688,Z6301,Z688,Z688⟩,⟨(R Z1923 u97 97),Z7577,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 (R u60 Z3019 60) 63),(R (R Z4859 u38 38) u102 102)⟩,⟨⟨Z963,(R Z6855 u99 99),Z963,Z963⟩,⟨Z2295,(R (R Z7716 u94 94) u104 104),Z2295,Z2295⟩,(R u127 Z3251 127),(R (R Z5229 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5589 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,Z7133,Z1371,Z1371⟩,(R u113 Z2568 113),Z3614⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5963 u18 18) u82 82),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R Z1631 u24 24),(R (R (R Z7252 u18 18) u44 44) u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2837 127),Z3832⟩,⟨⟨Z719,(R Z6595 u99 99),Z719,Z719⟩,⟨Z2040,(R Z7647 u44 44),Z2040,Z2040⟩,Z3124,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6895,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2345,(R Z7752 u104 104),Z2345,Z2345⟩,(R u63 (R u60 Z3270 60) 63),(R (R Z5255 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5263 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R (R Z6907 u18 18) u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2352,(R Z7759 u44 44),Z2352,Z2352⟩,(R u127 Z3292 127)⟩,⟨⟨Z249,(R (R Z5608 u38 38) u102 102),Z249,Z249⟩,⟨Z1382,(R (R Z7153 u44 44) u104 104),Z1382,Z1382⟩,(R u113 Z2575 113),Z3619⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6019,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R (R (R Z7258 u18 18) u82 82) u99 99) u104 104),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u127 Z2849 127),Z3863⟩,⟨⟨(R u15 Z726 15),(R Z6675 u44 44),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2051 u38 38),(R (R Z7653 u99 99) u104 104),(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u127 Z3152 127),Z5103⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5286 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6985 u94 94) u104 104),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2398 u102 102),(R Z7799 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3351⟩,⟨⟨(R u15 Z309 15),Z5712,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z7177 u18 18) u82 82) u94 94),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,Z2679,Z3665⟩,⟨⟨(R Z562 u76 76),Z6163,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1825,(R (R Z7279 u18 18) u82 82),Z1825,Z1825⟩,Z2912,Z4756⟩,⟨⟨(R u79 Z749 79),(R (R Z6752 u18 18) u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2143 42),Z7674,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3198,Z5144⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5509,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1288,(R (R Z7047 u18 18) u82 82),Z1288,Z1288⟩,⟨Z2478,(R Z7833 u44 44),Z2478,Z2478⟩,Z3434⟩,⟨⟨(R Z376 u24 24),(R (R Z5758 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1496 u94 94),(R (R Z7221 u18 18) u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2732 113),Z3735⟩,⟨⟨(R u79 Z647 79),(R (R Z6211 u18 18) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1870 u104 104),(R Z7427 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u60 (R u42 Z2981 42) 60),Z4815⟩,⟨⟨(R u79 Z786 79),(R Z6836 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2237 u99 99),(R Z7691 u94 94),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z3229 u94 94),(R (R Z5208 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5551 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z7114,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,(R u113 Z2530 113),Z3524⟩,⟨⟨(R u65 Z440 65),(R (R Z5815 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u86 Z2783 86),Z3795⟩,⟨⟨Z695,Z6470,Z695,Z695⟩,⟨Z2019,(R Z7633 u94 94),Z2019,Z2019⟩,(R u127 Z3057 127),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z6868 u104 104),Z1023,Z1023⟩,⟨Z2328,(R (R Z7723 u44 44) u94 94),Z2328,Z2328⟩,(R u127 Z3257 127),(R (R Z5237 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1159 88),(R (R Z6911 u18 18) u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2360 42),Z7763,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5653,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1392,(R Z7158 u44 44),Z1392,Z1392⟩,(R u49 Z2610 49),Z3635⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6067 u99 99),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R (R Z7264 u18 18) u82 82) u99 99),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2859,Z3874⟩,⟨⟨(R u15 Z731 15),Z6695,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2083,(R Z7660 u104 104),Z2083,Z2083⟩,(R u127 Z3163 127),Z5111⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5298 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1260 u17 17),(R Z7003 u99 99),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7819 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z335 79),(R (R Z5720 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z7183 u18 18) u44 44) u82 82),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R Z2696 u84 84),Z3689⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z6186 u18 18) u82 82),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1834,(R (R (R Z7285 u18 18) u44 44) u82 82),Z1834,Z1834⟩,(R u113 Z2943 113),(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2153 42),(R Z7678 u44 44),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3208,Z5154⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5522,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1294,(R (R Z7051 u18 18) u82 82),Z1294,Z1294⟩,⟨Z2499,Z7839,Z2499,Z2499⟩,Z3451⟩,⟨⟨(R u88 Z382 88),(R (R Z5792 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1503,(R (R Z7228 u18 18) u82 82),Z1503,Z1503⟩,(R u113 Z2743 113),Z3758⟩,⟨⟨(R u79 Z658 79),(R (R Z6219 u18 18) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7462,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R (R Z3012 u106 106) u124 124),Z4822⟩,⟨⟨(R u79 Z793 79),(R Z6843 u44 44),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2273,(R (R (R Z7698 u94 94) u99 99) u104 104),Z2273,Z2273⟩,(R u63 Z3237 63),(R (R Z5214 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5556 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z7121 u94 94) u104 104),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,Z2541,Z3561⟩,⟨⟨(R u65 Z449 65),Z5856,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u86 Z2797 86),Z3813⟩,⟨⟨Z704,(R Z6551 u44 44),Z704,Z704⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z7639 u94 94),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,(R Z3068 u124 124),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u86 Z1052 86),(R Z6875 u44 44),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2338,(R (R Z7736 u44 44) u99 99),Z2338,Z2338⟩,(R u127 Z3263 127),(R (R Z5246 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5274 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1168,(R (R Z6916 u18 18) u82 82),Z1168,Z1168⟩,⟨(R Z2372 u38 38),(R (R Z7776 u99 99) u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3318⟩,⟨⟨(R u86 Z281 86),Z5671,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u60 Z1401 60),(R Z7163 u44 44),(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u113 Z2633 113),Z3642⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6095,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1787 u33 33),(R (R Z7271 u18 18) u82 82),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z2884 u24 24),Z3879⟩,⟨⟨(R u15 Z737 15),Z6738,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2122,Z7664,Z2122,Z2122⟩,Z3175,(R (R Z5118 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5307 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1267,(R Z7030 u44 44),Z1267,Z1267⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7824 u44 44) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨(R u79 Z344 79),Z5727,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1468,(R (R Z7194 u18 18) u82 82),Z1468,Z1468⟩,Z2700,Z3707⟩,⟨⟨(R u15 Z619 15),(R (R (R Z6198 u18 18) u82 82) u99 99),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1859,(R (R Z7291 u18 18) u82 82),Z1859,Z1859⟩,(R u113 Z2953 113),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u15 Z761 15),(R (R Z6763 u18 18) u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u42 Z2157 42) u44 44),Z7682,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,Z3215,(R (R Z5160 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5532,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1301,Z7067,Z1301,Z1301⟩,⟨(R Z2504 u104 104),(R Z7847 u44 44),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3460⟩,⟨⟨(R u88 Z396 88),(R (R Z5803 u38 38) u102 102),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1510,(R (R Z7232 u18 18) u82 82),Z1510,Z1510⟩,Z2753,Z3762⟩,⟨⟨Z671,(R (R Z6227 u18 18) u82 82),Z671,Z671⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7567 u94 94),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z3016 u106 106),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6850 u99 99),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z7713 u44 44) u94 94) u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u127 Z3248 127),(R (R Z5225 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5581,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R Z7130 u104 104),Z1364,Z1364⟩,(R u49 Z2546 49),Z3589⟩,⟨⟨Z459,Z5939,Z459,Z459⟩,⟨(R Z1628 u24 24),(R (R Z7249 u18 18) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z2815 63),Z3829⟩,⟨⟨Z712,(R (R Z6583 u44 44) u99 99),Z712,Z712⟩,⟨Z2037,(R Z7643 u99 99),Z2037,Z2037⟩,(R u60 (R Z3095 u44 44) 60),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u86 Z1059 86),(R (R Z6884 u18 18) u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2342,(R (R Z7749 u44 44) u104 104),Z2342,Z2342⟩,(R u63 Z3267 63),(R (R Z5250 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6974,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2390,(R Z7784 u99 99),Z2390,Z2390⟩,Z3322⟩,⟨⟨(R u86 Z290 86),(R (R Z5677 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u60 (R u12 Z1410 12) 60),Z7167,(R u60 (R u12 Z1410 12) 60),(R u60 (R u12 Z1410 12) 60)⟩,(R u60 Z2652 60),Z3651⟩,⟨⟨(R u79 Z551 79),Z6147,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1819,(R (R (R Z7275 u18 18) u82 82) u104 104),Z1819,Z1819⟩,(R u88 Z2898 88),Z3883⟩,⟨⟨(R u79 Z744 79),(R Z6743 u44 44),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7670 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3194,Z5134⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5422 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1283 u81 81),(R (R Z7043 u18 18) u82 82),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2454,(R Z7829 u104 104),Z2454,Z2454⟩,Z3397⟩,⟨⟨Z354,(R (R Z5753 u38 38) u102 102),Z354,Z354⟩,⟨Z1492,(R (R Z7201 u18 18) u82 82),Z1492,Z1492⟩,(R u49 Z2707 49),Z3718⟩,⟨⟨(R u15 Z634 15),(R (R (R Z6205 u18 18) u82 82) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1866 u99 99) u104 104),Z7356,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2961,(R (R Z4780 u20 20) u84 84)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6827,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2212 u44 44),Z7686,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3225 u94 94),Z5167⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5542 u38 38) u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1317,Z7108,Z1317,Z1317⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3505⟩,⟨⟨(R u1 Z424 1),(R (R Z5808 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1519,(R (R Z7236 u18 18) u82 82),Z1519,Z1519⟩,(R (R Z2777 u22 22) u38 38),Z3773⟩,⟨⟨Z689,Z6302,Z689,Z689⟩,⟨Z1977,(R Z7578 u94 94),Z1977,Z1977⟩,(R u63 (R u60 Z3024 60) 63),Z4864⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6862,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2314,(R (R Z7717 u94 94) u104 104),Z2314,Z2314⟩,(R u127 Z3252 127),(R (R Z5231 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5597,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,Z7134,Z1375,Z1375⟩,(R u113 Z2569 113),Z3615⟩,⟨⟨(R u42 Z478 42),Z5991,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u88 Z1649 88),(R (R Z7253 u18 18) u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z2840 127),Z3854⟩,⟨⟨(R Z720 u94 94),(R Z6655 u44 44),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2047,Z7648,Z2047,Z2047⟩,(R u63 Z3127 63),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6900,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2347,(R Z7753 u104 104),Z2347,Z2347⟩,(R u63 (R u60 Z3271 60) 63),(R (R Z5258 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5264 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1154 u24 24),(R (R (R Z6908 u18 18) u82 82) u99 99),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2354 42),(R Z7760 u44 44),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z5619 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1388,(R Z7154 u104 104),Z1388,Z1388⟩,(R Z2593 u82 82),Z3620⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z6034 u18 18) u82 82),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1754,(R (R (R Z7259 u18 18) u82 82) u99 99),Z1754,Z1754⟩,(R u127 Z2850 127),Z3864⟩,⟨⟨(R u15 Z727 15),(R Z6679 u44 44),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2052 u38 38),(R (R Z7655 u44 44) u99 99),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u127 Z3153 127),Z5104⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5287 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6992 u99 99),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7805,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),Z5716,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z7179 u18 18) u82 82) u99 99),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2685,Z3668⟩,⟨⟨(R u12 Z579 12),(R (R Z6170 u18 18) u82 82),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1828,(R (R Z7282 u18 18) u82 82),Z1828,Z1828⟩,(R u49 Z2921 49),Z4757⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2144 42),Z7675,(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3199,Z5147⟩⟩,⟨⟨⟨Z141,Z5510,Z141,Z141⟩,⟨Z1289,(R (R (R Z7048 u18 18) u44 44) u82 82),Z1289,Z1289⟩,⟨(R Z2479 u44 44),(R Z7834 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3437⟩,⟨⟨(R Z377 u24 24),(R (R Z5760 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1497 u94 94),(R (R (R Z7222 u18 18) u44 44) u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2733 113),Z3739⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6214 u18 18) u44 44) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7429 u44 44),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u42 Z2984 42),Z4816⟩,⟨⟨(R u79 Z787 79),(R Z6839 u99 99),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2238,(R (R Z7692 u44 44) u94 94),Z2238,Z2238⟩,(R u63 Z3232 63),(R (R Z5210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5553 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z7115,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u113 Z2531 113),Z3536⟩,⟨⟨(R u65 Z441 65),Z5827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z7241 u18 18) u82 82) u94 94) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u86 Z2788 86),Z3799⟩,⟨⟨Z696,Z6490,Z696,Z696⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z7636 u94 94) u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R u127 Z3061 127),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6871,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2329,(R (R Z7724 u44 44) u94 94),Z2329,Z2329⟩,(R u127 Z3259 127),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5269 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z6912 u18 18) u44 44) u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2361 42),Z7765,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5654 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1393,Z7159,Z1393,Z1393⟩,(R u113 Z2621 113),Z3637⟩,⟨⟨Z512,Z6079,Z512,Z512⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R (R Z7265 u18 18) u82 82) u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2860,Z3875⟩,⟨⟨(R u15 Z733 15),(R (R Z6714 u18 18) u82 82),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u42 Z2084 42),Z7661,(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3164 127),Z5112⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5302 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1262,(R Z7008 u99 99),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7820 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3372⟩,⟨⟨(R u79 Z340 79),(R (R Z5721 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R (R Z7190 u18 18) u82 82),Z1447,Z1447⟩,(R (R Z2697 u84 84) u124 124),Z3690⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R (R Z6190 u18 18) u82 82) u94 94),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1837,(R (R (R Z7286 u18 18) u44 44) u82 82),Z1837,Z1837⟩,(R u113 Z2946 113),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨Z758,(R (R Z6758 u18 18) u82 82),Z758,Z758⟩,⟨(R u42 Z2154 42),(R Z7679 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3209,Z5156⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5523 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1295,(R (R Z7052 u18 18) u82 82),Z1295,Z1295⟩,⟨(R Z2501 u104 104),Z7840,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3452⟩,⟨⟨(R u88 Z385 88),(R (R Z5793 u38 38) u102 102),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1504,(R (R (R Z7229 u18 18) u82 82) u99 99),Z1504,Z1504⟩,(R u113 Z2744 113),Z3759⟩,⟨⟨(R u79 Z659 79),(R (R Z6222 u18 18) u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,(R Z7470 u104 104),Z1911,Z1911⟩,(R Z3013 u124 124),Z4838⟩,⟨⟨(R u79 Z794 79),Z6845,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z7700 u44 44) u94 94) u99 99),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u63 Z3239 63),(R (R Z5221 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5558 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z7122 u94 94),Z1341,Z1341⟩,(R u49 Z2542 49),Z3566⟩,⟨⟨(R u65 Z450 65),Z5863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7246 u18 18) u82 82) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2800 u102 102),Z3816⟩,⟨⟨Z706,Z6555,Z706,Z706⟩,⟨(R Z2029 u99 99),(R Z7640 u94 94),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u60 Z3086 60),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u86 Z1053 86),(R Z6877 u44 44),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2339,(R Z7738 u99 99),Z2339,Z2339⟩,Z3264,(R (R Z5247 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5276 u20 20) u84 84),Z35,Z35⟩,⟨Z1174,Z6919,Z1174,Z1174⟩,⟨Z2377,(R (R (R Z7777 u44 44) u99 99) u104 104),Z2377,Z2377⟩,Z3319⟩,⟨⟨Z284,(R (R Z5674 u38 38) u102 102),Z284,Z284⟩,⟨(R u60 (R u12 Z1404 12) 60),(R Z7164 u44 44),(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R u113 Z2635 113),Z3644⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6102 u18 18) u82 82),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1788 u33 33),(R (R (R Z7272 u18 18) u82 82) u104 104),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2886,Z3880⟩,⟨⟨(R u15 Z741 15),(R Z6739 u99 99),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7667 u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3177,Z5127⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5309 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1268,(R (R Z7040 u18 18) u82 82),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7826 u44 44) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3380⟩,⟨⟨(R u79 Z346 79),Z5738,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R (R (R Z7195 u18 18) u82 82) u104 104),Z1471,Z1471⟩,(R u49 Z2701 49),Z3708⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6199 u18 18) u82 82) u99 99),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1860,(R (R Z7292 u18 18) u82 82),Z1860,Z1860⟩,(R u113 Z2955 113),(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),Z6819,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u42 Z2159 42) u44 44),Z7683,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,Z3217,(R (R Z5161 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5533 u38 38) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1304,Z7095,Z1304,Z1304⟩,⟨(R Z2505 u104 104),(R Z7848 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3465⟩,⟨⟨(R Z401 u104 104),(R (R Z5804 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1512,(R (R (R Z7233 u18 18) u44 44) u82 82),Z1512,Z1512⟩,(R Z2774 u38 38),Z3763⟩,⟨⟨Z676,(R (R Z6230 u18 18) u82 82),Z676,Z676⟩,⟨(R (R Z1920 u97 97) u102 102),Z7568,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R (R Z3017 u106 106) u124 124),Z4855⟩,⟨⟨Z960,(R (R Z6851 u44 44) u99 99),Z960,Z960⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7714 u94 94) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u127 Z3249 127),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5583,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z7131,Z1369,Z1369⟩,(R u49 Z2547 49),Z3598⟩,⟨⟨(R u12 Z471 12),Z5943,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1629,(R (R (R Z7250 u18 18) u82 82) u104 104),Z1629,Z1629⟩,(R u63 Z2826 63),Z3830⟩,⟨⟨Z715,(R Z6587 u99 99),Z715,Z715⟩,⟨Z2038,(R Z7645 u104 104),Z2038,Z2038⟩,(R u60 (R Z3096 u44 44) 60),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z1075 u81 81),Z6891,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2343,(R Z7750 u104 104),Z2343,Z2343⟩,(R u63 Z3268 63),(R (R Z5253 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6975 u104 104),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7785 u99 99),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3325⟩,⟨⟨(R Z295 u102 102),(R (R Z5679 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z7169,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,(R u60 Z2658 60),Z3660⟩,⟨⟨(R u79 Z555 79),(R Z6151 u44 44),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1821,(R (R (R Z7276 u18 18) u82 82) u104 104),Z1821,Z1821⟩,(R u88 Z2900 88),Z3885⟩,⟨⟨(R u79 Z745 79),Z6745,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2135 u97 97),(R Z7671 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3195,Z5137⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5427,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1285 u81 81),(R (R (R Z7044 u18 18) u82 82) u99 99),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2475 u44 44),(R Z7830 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3399⟩,⟨⟨Z364,(R (R Z5755 u38 38) u102 102),Z364,Z364⟩,⟨Z1493,(R (R Z7215 u18 18) u82 82),Z1493,Z1493⟩,(R u49 Z2719 49),Z3719⟩,⟨⟨Z643,(R (R (R Z6206 u18 18) u82 82) u104 104),Z643,Z643⟩,⟨(R (R Z1867 u99 99) u104 104),Z7361,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z2965,(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z6829 u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2218,Z7687,Z2218,Z2218⟩,(R Z3226 u94 94),Z5169⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5547,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1318,(R Z7111 u104 104),Z1318,Z1318⟩,(R u113 Z2525 113),Z3506⟩,⟨⟨(R u1 Z426 1),(R (R Z5810 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1525 u22 22),(R (R Z7237 u18 18) u82 82),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R (R Z2778 u22 22) u38 38),Z3774⟩,⟨⟨Z690,Z6462,Z690,Z690⟩,⟨Z1978,(R Z7587 u94 94),Z1978,Z1978⟩,(R u63 (R u60 Z3025 60) 63),Z4867⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6863 u104 104),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2318,(R (R Z7718 u44 44) u94 94),Z2318,Z2318⟩,(R u127 Z3253 127),(R (R Z5232 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5599 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,Z7136,Z1376,Z1376⟩,(R u113 Z2570 113),Z3616⟩,⟨⟨Z491,(R Z5995 u99 99),Z491,Z491⟩,⟨(R u88 Z1650 88),(R (R Z7254 u18 18) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u127 Z2841 127),Z3858⟩,⟨⟨(R Z721 u94 94),Z6659,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2048,Z7649,Z2048,Z2048⟩,(R u63 Z3128 63),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z6901 u18 18) u82 82),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2348,(R Z7754 u44 44),Z2348,Z2348⟩,(R u63 Z3272 63),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26086 ok26086)
