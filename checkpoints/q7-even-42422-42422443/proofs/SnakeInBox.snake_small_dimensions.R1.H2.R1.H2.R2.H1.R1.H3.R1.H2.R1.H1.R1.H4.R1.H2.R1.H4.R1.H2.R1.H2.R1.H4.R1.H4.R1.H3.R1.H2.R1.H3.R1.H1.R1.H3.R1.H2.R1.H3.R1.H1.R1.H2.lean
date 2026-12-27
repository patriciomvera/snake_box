import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 127550597431332) (lf 57349)) (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 9298239990318203011150) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 122608700719172) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 3408249) (lf 8560172053591711318066) (lf 15944059559941)) (node (lf 135801968418983) (lf 918839888777314350) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 115455096930316) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 118760074477656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188423) (lf 1008906383028650038) (lf 1044942872938086468) (lf 188423)) (node (lf 680003) (lf 927853685638807606) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 108858027065380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 972886377069330444) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 8264952072126085890064) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 1117004871196672072) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388489) (lf 12818677802) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3490135) (lf 945857087958302758) (lf 1335435)) (node (lf 1974465) (lf 927840484519739432) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724918087124272316468) (lf 108858899685446) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956871) (lf 3506559) (lf 1044942878038360132) (lf 9731956871)) (node (lf 1531963) (lf 136351119769646) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 81370236092436) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 134153237332076) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261056276323024916) (lf 1135012670153392192) (lf 990910671452045392) (lf 1261056276323024916)) (node (lf 918844288368394372) (lf 105565599039546) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 127558314950692) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 882786895388770324) (lf 8657969217) (lf 8657969217))) (node (node (lf 270353) (lf 927853683088670736) (lf 270353) (lf 270353)) (node (lf 8634058123378647646346) (lf 8265123239698251857992) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 972882534818578482) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 5369053220) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 972868786225610790) (lf 4764852231)) (node (lf 8929061901273753084066) (lf 13422362664) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510288983) (lf 107764958093380) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 963859940924637212) (lf 118759604551760) (lf 1187983)) (node (lf 16980074653) (lf 8855337974269622157364) (lf 16980074653) (lf 16980074653)) (node (lf 794719) (lf 909808494965243924) (lf 794719) (lf 794719)) (node (lf 70926889558109) (lf 5369004044) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698373275) (lf 14631067738) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 8265042170506912530496) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 801722100888190996) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 123154966773776) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 16107798640) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 12819300432) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 115461069619236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960827551876) (lf 3244397) (lf 972888576092618794) (lf 109960827551876)) (node (lf 12416622741) (lf 14362001448) (lf 12416622741) (lf 12416622741)) (node (lf 136354476007624) (lf 105015306240012) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528440295513) (lf 972892974609006674) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161240211) (lf 11677319203) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 1564859) (lf 8265123228703135580212) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 1098959680724262932) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007735) (lf 1044932977064558604) (lf 1007735) (lf 1007735))) (node (node (lf 14832345237) (lf 7084252365015470014480) (lf 14832345237) (lf 14832345237)) (node (lf 48933703852101) (lf 123158187999296) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 14966784042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424531) (lf 945857086750343188) (lf 3424531) (lf 3424531))) (node (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192721) (lf 1135039061183922288) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 891820484734795844) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293509) (lf 108858899480612) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 101166210170918) (lf 155655)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 136353804124246) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315731) (lf 909835982755938374) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930122) (lf 3506553) (lf 990889780731052082) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 918844286823890990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 122610042732556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 1098997064119607384) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838659591) (lf 864793393975787578) (lf 1044943972181082182) (lf 5838659591)) (node (lf 1728707) (lf 113261912113206) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 12818448420) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 127550328799244) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 102264245534736) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 8265069196502723313736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465828) (lf 134155384815658) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 101166210138148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1098979475289178150) (lf 1089541)) (node (lf 32439284441139) (lf 1135006070465789992) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 9150593984532266614870) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320629) (lf 111057050402890) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 1335363) (lf 108863999836230) (lf 11745222791)) (node (lf 12550824091) (lf 100067638165556) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766813) (lf 105013292908564) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 747678904554258444) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1671203) (lf 1044956066809086032) (lf 1269787)) (node (lf 1630279) (lf 13691732026) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 14966161444) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 990873288056274964) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 1008918476381487120) (lf 6509830161) (lf 6509830161)) (node (lf 120960038027460) (lf 9150593976835685220424) (lf 120960038027460) (lf 120960038027460)) (node (lf 13429788193594314408036) (lf 1044932977064927282) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 134148203560996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1098976173398310954) (lf 1171591)) (node (lf 1482805) (lf 113263388508200) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 127558314950719) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 122610042732624) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 100066497314856) (lf 134152767570000) (lf 3422724115)) (node (lf 2072769) (lf 1008918478797406260) (lf 2072769) (lf 2072769)) (node (lf 1843423) (lf 122605479264276) (lf 1843423) (lf 1843423)) (node (lf 14020102025499227553884) (lf 134148203511820) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237069845) (lf 16107462768) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489772093634) (lf 13691781184) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 1004421475300212774) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 1098959680723828756) (lf 3318163) (lf 3318163))) (node (node (lf 10773132748219717271556) (lf 8265105194513416765456) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 999912930287337614) (lf 1008923977966157910) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 118760075100248) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 12348915748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13422952580) (lf 3285391) (lf 7248412714) (lf 13422952580)) (node (lf 1098979476296319124) (lf 16643981352) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 67626206978123) (lf 107764957872140) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515480) (lf 1044950569250971730) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1946329093) (lf 864790095440904244) (lf 7969903274725300846660) (lf 1946329093)) (node (lf 175926223028256) (lf 7379562420672666271798) (lf 175926223028256) (lf 175926223028256)) (node (lf 1013431976714764448) (lf 12818137124) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974943) (lf 12348686348) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 8855139796094808195088) (lf 778273) (lf 778273)) (node (lf 12101460473106039095364) (lf 8043744292016778559552) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 66528037642281) (lf 108864469516330) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 882786896194338836) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 7600959364060951412764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078771728) (lf 123159127523406) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541480) (lf 122608700489796) (lf 140753663541480) (lf 140753663541480)) (node (lf 3227975) (lf 120952453726244) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 7231925408891845099558) (lf 1106053)) (node (lf 16040452239) (lf 136349911810076) (lf 16040452239) (lf 16040452239)) (node (lf 65426915254343) (lf 136354072559706) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 3375485) (lf 972875383295377458) (lf 1140973575)) (node (lf 136902151184567) (lf 963882482120966190) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 127550328922124) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360920) (lf 120953527591004) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 972886378411655238) (lf 12282159239)) (node (lf 11953940559313576148996) (lf 123157516910646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 122609640030244) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 1044953867785797644) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 8265006115321614434320) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 119860189937736) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 882803389875388466) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3260709) (lf 945847186716147748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 9002893904764476096550) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 900825483422728232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 9150593986731289870426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863588) (lf 972888576562495562) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 108864000065606) (lf 1187857)) (node (lf 1126004372998078618) (lf 7600923348458071916596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053652125) (lf 1004400583371014164) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846315707) (lf 81369229328396) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 119860458971226) (lf 1099005860212703312) (lf 6107389979)) (node (lf 56630687883271) (lf 117660227125306) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 105014500868134) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 747678904822841364) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813457) (lf 113259361976336) (lf 15100813457) (lf 15100813457)) (node (lf 14765629636) (lf 981897982155374670) (lf 14765629636) (lf 14765629636)) (node (lf 1639378441600868452) (lf 1099000916571226162) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309875) (lf 97861903990820) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 12348686378) (lf 11208351879)) (node (lf 64324987297813) (lf 131955086458920) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 81370235961356) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880247) (lf 127550328922192) (lf 16577880247) (lf 16577880247))) (node (node (lf 82814444134824463330082835) (lf 13691543592) (lf 1044953873154637912) (lf 82814444134824463330082835)) (node (lf 16980025501) (lf 8855364995867386429492) (lf 16980025501) (lf 16980025501)) (node (lf 1843297) (lf 972858889748545556) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 91264834125836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875817996) (lf 1080981569252753494) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 1117004870659801152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 91266713640998) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 801722102901522452) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 9298167898639304491024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434569) (lf 1008926176989413466) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 127556168122472) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 945863679390810148) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 118754504278058) (lf 2885787659)) (node (lf 11437512784544503578646) (lf 1117015860944044072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 108858027065356) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 1098993765584724050) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810733704834072708) (lf 963869287243235380) (lf 107759387934788) (lf 810733704834072708)) (node (lf 1581241) (lf 8265006136212335362102) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 12348547108) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 127555697704972) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1080943082922639376) (lf 188431) (lf 188431)) (node (lf 14564270279) (lf 8855446067257749012544) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 14965932074) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473689) (lf 972858889278717972) (lf 3473689) (lf 3473689))) (node (node (lf 162730472685604) (lf 8855337961075482624028) (lf 162730472685604) (lf 162730472685604)) (node (lf 50033618214931) (lf 8265105228598277226574) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 972885278027612228) (lf 7852679219) (lf 7852679219)) (node (lf 3424585) (lf 1044950569250865188) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 882806693175001126) (lf 1138823)) (node (lf 1433745) (lf 8855446047466539712540) (lf 1433745) (lf 1433745)) (node (lf 65426780905495) (lf 138553498501216) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 990900776048754758) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239495) (lf 3539325) (lf 107764488208452) (lf 3154239495)) (node (lf 1116998273120780468) (lf 117659421818926) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1567305453124927516) (lf 14966161420) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854497302006923448) (lf 127550597431391) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5972877333) (lf 12886237248) (lf 8560262138778398425162) (lf 5972877333)) (node (lf 112713432342661) (lf 8855401025763917086774) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 120952655151140) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 134148204101644) (lf 8658034801) (lf 8658034801))) (node (node (lf 270365) (lf 7896107262643771342864) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 138551887888456) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 105015306485810) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 1098969576328445988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1613957) (lf 3293533) (lf 1044926379995037734) (lf 1613957)) (node (lf 133602945179827) (lf 1008911876090232872) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1044957722653294666) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1225023080250851340) (lf 810737553593761820) (lf 1044946176573243466) (lf 1225023080250851340)) (node (lf 1532085) (lf 918844287226544180) (lf 1532085) (lf 1532085)) (node (lf 9298167940976811278492) (lf 882786897200971796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9298289549712696230074) (lf 91262015537164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 131955086876784) (lf 1098997064119713880) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 8855419042361449857082) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 105015709843494) (lf 16443547845) (lf 16443547845)) (node (lf 9482761497348356702400) (lf 747678907372978196) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 303139) (lf 8855364976076177129488) (lf 303139) (lf 303139)) (node (lf 100948774286038799349235726) (lf 1135020369486250062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960527) (lf 108864470450246) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 107764488110116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 134152767569962) (lf 13356032135)) (node (lf 134702591025331) (lf 963883575726948392) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687688) (lf 14965571596) (lf 123159866687688) (lf 123159866687688)) (node (lf 9150697582724241866934) (lf 14966161488) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 123156241842216) (lf 127555697737832) (lf 14161191059)) (node (lf 516155) (lf 131953475846196) (lf 516155) (lf 516155)) (node (lf 106389051217826615441096736) (lf 1044957719029415956) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606975708) (lf 1098969576328445964) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14832345243) (lf 1117015863829921888) (lf 14832345243) (lf 14832345243)) (node (lf 57729259987013) (lf 8855365002464456196160) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 105015306240042) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 882806691967041556) (lf 3375377) (lf 3375377))) (node (node (lf 56628540153895) (lf 95667980976156) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434513) (lf 1080987069562355808) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 12348915807) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178821) (lf 107759387836452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624270987) (lf 3342709) (lf 972878686527881266) (lf 13624270987)) (node (lf 135802102669491) (lf 8264952088618760306734) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 12818448396) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 1004423677678944344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 810733704834072708) (lf 112162401181750) (lf 8560262135479863541828) (lf 810733704834072708)) (node (lf 17248559289) (lf 109963377180726) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 107764957872164) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 945863679390810124) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 7379508356586416799760) (lf 1319067) (lf 1319067)) (node (lf 15638012101) (lf 963882483865796680) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 122610311200810) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 1098959680724140052) (lf 3440925) (lf 3440925))) (node (node (lf 58827831894059) (lf 1008918477186793500) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512453668770955282) (lf 8855446074954330406990) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332403) (lf 1044942872669577284) (lf 8255332403) (lf 8255332403)) (node (lf 3260747) (lf 118754504278052) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 1099005860212703268) (lf 90117)) (node (lf 25841409253391) (lf 8043708243428550230044) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 119861129461846) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662515) (lf 1098986074036666436) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9002893911361545863218) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 122609640030220) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238745) (lf 118754504335448) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 450583) (lf 1080963977066709046) (lf 9003056050843736145988) (lf 450583)) (node (lf 1614019) (lf 13691699254) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 122608834625572) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 972888576092618764) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 8855247882485865283600) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 113263120072776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835899593) (lf 14966161450) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 1098959680724369428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3178841) (lf 972878685722574886) (lf 1597579)) (node (lf 1974417) (lf 12080021544) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 8855419057754612645974) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798452) (lf 122608834936902) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892722831) (lf 3539327) (lf 107764488437828) (lf 13892722831)) (node (lf 32439015923739) (lf 138550143057966) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 122605478903828) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266907) (lf 134148204101727) (lf 8255266907) (lf 8255266907))) (node (node (lf 153937533648916) (lf 13422362659) (lf 1044953867785797712) (lf 153937533648916)) (node (lf 8412634141899923931268) (lf 109963645616186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7248273444) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 891794094777729044) (lf 8657838145) (lf 8657838145))) (node (node (lf 532513) (lf 13691387920) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 8855419050058031251528) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 972875382422962226) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 118753161723940) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1098969576329019430) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 963880277192015912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882121) (lf 122609103093823) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 115455096930384) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 1008895937198424092) (lf 120958627840080) (lf 1319057)) (node (lf 1581237) (lf 927853685504589876) (lf 1581237) (lf 1581237)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 118753161674764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 15033172003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 8855337980866691924032) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 122606687223846) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 101165002211348) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 131951059927056) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 16644669560) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 12348809296) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 118759604551716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960827551876) (lf 3260781) (lf 118753162035242) (lf 109960827551876)) (node (lf 16443187381) (lf 14630469672) (lf 16443187381) (lf 16443187381)) (node (lf 1794139) (lf 122607492284428) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 1004421478253002834) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 11678277678) (lf 8560181070686570725444) (lf 14161436819)) (node (lf 1564855) (lf 8855446060660679245876) (lf 1564855) (lf 1564855)) (node (lf 123709890961569) (lf 1099000914557960212) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007727) (lf 107764488110092) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084564) (lf 7600761199080276983824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 107764957872170) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178773) (lf 972878684514615316) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 918839887569354780) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771784) (lf 1135043459230433400) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577380161132188991568) (lf 1004411581708681284) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342661) (lf 1098987168514752548) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 882796790993469478) (lf 155659)) (node (lf 11142328850567594819598) (lf 119857237147676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 138552827412566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 1004413780866187334) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 97863783284786) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 109962840309806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 120952655151116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 1099000919121363032) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 900822190994817082) (lf 108858899562566) (lf 5838921751)) (node (lf 1613893) (lf 8265069186607118663734) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 6375997476) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 7248412684) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 918839886764048400) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 8855365006862502707272) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992019110461640) (lf 105015709941810) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178789) (lf 882796790993436708) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 882796791798988838) (lf 1409392645)) (node (lf 32439150206995) (lf 900819985864507432) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 122609103142986) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 734172510832263184) (lf 945864785747656774) (lf 13892706439)) (node (lf 16845856947) (lf 102266661453876) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218701) (lf 81370236141588) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599003) (lf 81366679191564) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1671331) (lf 120953527566416) (lf 3959660571)) (node (lf 47834058006599) (lf 963882482926272570) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 134153237332004) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 1044916484390027284) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 1080976070419546128) (lf 6510092321) (lf 6510092321)) (node (lf 13758972100) (lf 9150666034429723279432) (lf 13758972100) (lf 13758972100)) (node (lf 1639371844329750628) (lf 1044957721042681906) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522863) (lf 101167015542820) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3539297) (lf 107764488110122) (lf 1237127)) (node (lf 29140480991253) (lf 1671208) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 127556167467103) (lf 8120967257) (lf 8120967257)) (node (lf 16712130775) (lf 120952655151184) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 105564055535656) (lf 972892980581695570) (lf 5570207763)) (node (lf 16980123805) (lf 1080976072835465268) (lf 16980123805) (lf 16980123805)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 801731996492808204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143888187405) (lf 16107044931) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 963882483328925760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 1004423674323501094) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 828760197903564820) (lf 3326211) (lf 3326211))) (node (node (lf 10773348927599102173218) (lf 8265123208911926280208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1071978770998050958) (lf 1080981572004216918) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 118759604609112) (lf 16040911023) (lf 16040911023)) (node (lf 3375425) (lf 134152767569956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3457393) (lf 134148203872298) (lf 1138699)) (node (lf 1499191) (lf 16912449576) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 107758515421196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164312) (lf 1044957723190165586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3557007381) (lf 112162266964020) (lf 9002920942854914785348) (lf 3557007381)) (node (lf 175930450911294) (lf 918839889314185270) (lf 175930450911294) (lf 175930450911294)) (node (lf 9445746397716005191840) (lf 6375686180) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 909407) (lf 115461069619212) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 900799095143464976) (lf 221207) (lf 221207)) (node (lf 12101532535098593321030) (lf 8265105220901695832128) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 122608834625578) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375385) (lf 8560172037099036901396) (lf 3375385) (lf 3375385))) (node (node (lf 1035927981061849222) (lf 109961632350236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078722576) (lf 131955220676686) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 127550328799268) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 8117369124431514189862) (lf 1138821)) (node (lf 131403384938639) (lf 138548935098396) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 138553095848026) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 1004418178912763974) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 3391869) (lf 9002983983354093436978) (lf 3154255887)) (node (lf 136902151184565) (lf 1008918478394753070) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605853) (lf 127558314950668) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 122610311331932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 1116994973108994106) (lf 972888576092667978) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 131953610063926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 118760074313764) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 118754504278028) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 8855301925681393827856) (lf 1826959) (lf 1826959)) (node (lf 120410282221707) (lf 123158724870216) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 972868784883023908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 9002920926362240368678) (lf 4630683653)) (node (lf 92487031319406406267060242) (lf 112163071459368) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191327264458147414166) (lf 9298239996915272777818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 1004421477716131914) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361898509) (lf 1134996725959720976) (lf 1098987173078532166) (lf 44531361898509)) (node (lf 12953542837) (lf 105565196386356) (lf 12953542837) (lf 12953542837)) (node (lf 1135030266232520908) (lf 105015709696020) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846250203) (lf 1044916484389896204) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 123158993305635) (lf 134148204101712) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 123157785346106) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 122606686912550) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 6567788569145960087572) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 7896134284241535614992) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1008919579919646798) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 107764958822468) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 972875381952888868) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 118759604551722) (lf 13355835527)) (node (lf 1387172460461703188) (lf 136353133035560) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930391) (lf 122605478772748) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 127558314950736) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1335336) (lf 118759604715608) (lf 10134659219)) (node (lf 2072733) (lf 117659824472116) (lf 2072733) (lf 2072733)) (node (lf 53332555800657) (lf 1004421474092253204) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050869) (lf 945847186716147724) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478164982626875768844) (lf 1117010366271782998) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1646665) (lf 1135019269169315904) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 122606687453222) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 7969795161945964691476) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 9298239956233342550032) (lf 1368103) (lf 1368103)) (node (lf 44535523123217) (lf 1080983771027472474) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 127555697705055) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506497) (lf 972885277557686308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033271307) (lf 3178869) (lf 882806693980307506) (lf 5033271307)) (node (lf 11437512784544503480342) (lf 1117024657037197352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003542139091) (lf 122608834625548) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554777) (lf 1099000918718709842) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 1008905283517022260) (lf 1098986069003206724) (lf 85771907383428)) (node (lf 1581217) (lf 9298023804341949300790) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 12819300388) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 12348915724) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 1116971880478474256) (lf 778263) (lf 778263)) (node (lf 15638012103) (lf 9298167925027583557696) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 122609640030250) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490073) (lf 990873288056635412) (lf 3490073) (lf 3490073))) (node (node (lf 162734700568614) (lf 13691486236) (lf 162734700568614) (lf 162734700568614)) (node (lf 12470512453668972421186) (lf 8855401038958056620110) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896979) (lf 1004421477313478724) (lf 7986896979) (lf 7986896979)) (node (lf 3162443) (lf 115455969345572) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 891813892429758502) (lf 1204359)) (node (lf 1974447) (lf 112161863352360) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151174) (lf 136355548954736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250681444) (lf 1004423676470984774) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723143) (lf 3359103) (lf 945863686236028996) (lf 5301723143)) (node (lf 136351858475188) (lf 119858445107246) (lf 136351858475188) (lf 136351858475188)) (node (lf 12839492374438441861148) (lf 134153237331980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854496202495295672) (lf 127558314983528) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5972959253) (lf 963875884313002048) (lf 972888577434910794) (lf 5972959253)) (node (lf 125907571875973) (lf 9298122883533751631926) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 122610311200804) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 747678904554389524) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 8043681215233716191248) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 8265105225299742343240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7315742763) (lf 97862910869554) (lf 7315742763) (lf 7315742763)) (node (lf 3457321) (lf 97859890659364) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 91266713518118) (lf 13221666949)) (node (lf 102816619585683) (lf 1080969471201902632) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 105013293342740) (lf 1777753) (lf 1777753)) (node (lf 1135043461982748852) (lf 111057922941002) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10035389081661512728588) (lf 819744752848519196) (lf 111063023321162) (lf 10035389081661512728588)) (node (lf 16980074677) (lf 7600959377255090946100) (lf 16980074677) (lf 16980074677)) (node (lf 1135028616763637916) (lf 1004410478975811604) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2072701) (lf 97859890610188) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 13825761358) (lf 1044956067077619804) (lf 14698111123)) (node (lf 118211393167559) (lf 918844288031850560) (lf 118211393167559) (lf 118211393167559)) (node (lf 134155989721284) (lf 122607895887910) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162371) (lf 8117315071340380995604) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 9298086833846011674640) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 14362968150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 122608835559494) (lf 7449731119) (lf 7449731119)) (node (lf 3506487) (lf 108863999754276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490069639) (lf 3309929) (lf 107757508788266) (lf 13490069639)) (node (lf 12148170901) (lf 1008919572671741992) (lf 12148170901) (lf 12148170901)) (node (lf 136354476007638) (lf 105014500835340) (lf 136354476007638) (lf 136354476007638)) (node (lf 2039929) (lf 134153237332048) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 136350381572136) (lf 1099005864776204392) (lf 12013723795)) (node (lf 516151) (lf 136351522422836) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 105013293449236) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 12348375052) (lf 1056887) (lf 1056887))) (node (node (lf 10805813397) (lf 1117024659922944112) (lf 10805813397) (lf 10805813397)) (node (lf 48933703852103) (lf 9298086860234290741312) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642343) (lf 122607492284458) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 891813891221798932) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 7379508363183486566428) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192777) (lf 1117015866581385312) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 14966784108) (lf 70926084186193) (lf 70926084186193)) (node (lf 3195205) (lf 1098986069003108388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624369291) (lf 3252619) (lf 1044936280565940274) (lf 13624369291)) (node (lf 101717107859607) (lf 7379517380278345973806) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 6375997452) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775325369) (lf 1044953873624399960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966516703364) (lf 927841589735833654) (lf 972885278900027460) (lf 98966516703364)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 942187) (lf 107758515421220) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 972885277557686284) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 918833289694183440) (lf 1319063) (lf 1319063)) (node (lf 15638143177) (lf 981896882375311432) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 127556167467050) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473693) (lf 8560262109091584475156) (lf 3473693) (lf 3473693))) (node (node (lf 10994520702000933650442) (lf 1080976071224852508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 9150593980134220103758) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 1044957722250641476) (lf 7718199347) (lf 7718199347)) (node (lf 3293515) (lf 1098997064119549988) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 548869) (lf 3539279) (lf 134148204101668) (lf 548869)) (node (lf 61026049810471) (lf 8265069172313467502620) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 123159664394326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880275) (lf 1098986069003329604) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 9002902918560800620594) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 8265006131814288850990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 118760074313740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 122610042896472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 712727) (lf 1116992774085738550) (lf 1098986069003436100) (lf 712727)) (node (lf 1630403) (lf 963882482657837110) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 111057050353700) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 118753162035212) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 918834389205827600) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 7896134315027861192776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803273) (lf 134153237332010) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 91262283989028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3211609) (lf 1044936279760633894) (lf 1335443)) (node (lf 131954281660560) (lf 1008905279020367912) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 9150566962934502342742) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250566708) (lf 1098987168514957382) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222795) (lf 100066497421366) (lf 1098986073566904388) (lf 11745222795)) (node (lf 11585104751532957909018) (lf 7379517383576880857140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766861) (lf 860278798225293332) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255135803) (lf 134155384815724) (lf 8255135803) (lf 8255135803))) (node (node (lf 153937533730838) (lf 13422362691) (lf 118754504278096) (lf 153937533730838)) (node (lf 1026930679425286276) (lf 8043681238323460374586) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 12818677796) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 81369229459476) (lf 17249050873) (lf 17249050873))) (node (node (lf 794657) (lf 963882480107700240) (lf 794657) (lf 794657)) (node (lf 121509793849541) (lf 9150566955237920948296) (lf 121509793849541) (lf 121509793849541)) (node (lf 137454927306954) (lf 1004421476105519154) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359023) (lf 127550328487972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 97861903990826) (lf 4765048839)) (node (lf 8929061900174174208146) (lf 1008916274136809512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973401673) (lf 115461539487826) (lf 5973401673) (lf 5973401673)) (node (lf 113038991888536552793096246) (lf 122609640030288) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1204243) (lf 1116982328255512604) (lf 127555697705040) (lf 1204243)) (node (lf 16980123829) (lf 13691682868) (lf 16980123829) (lf 16980123829)) (node (lf 778327) (lf 105013293219860) (lf 778327) (lf 778327)) (node (lf 14020102025499227619436) (lf 127550328438796) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 9298059838636526469184) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 945860936248999974) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 81369229508628) (lf 3285391) (lf 3285391))) (node (node (lf 29139809902597) (lf 136349106503696) (lf 29139809902597) (lf 29139809902597)) (node (lf 131405532717199) (lf 16913105020) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 14966784080) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 120958627840036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13422870660) (lf 3309933) (lf 120952453726250) (lf 13422870660)) (node (lf 134702591025301) (lf 15033172008) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 12819300364) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 990907373118521426) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 11677491246) (lf 9002902928456405270596) (lf 1220629)) (node (lf 1564847) (lf 9298167918430513791028) (lf 1564847) (lf 1564847)) (node (lf 141302345474209) (lf 105014500835364) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007711) (lf 108863999754252) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 85771570872336) (lf 270359) (lf 270359)) (node (lf 57730333745221) (lf 136352327729216) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 107758515421226) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277077) (lf 1044936278552674324) (lf 3277077) (lf 3277077))) (node (node (lf 819750800901554310) (lf 105563585773596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396644407632502259728) (lf 117661569302606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194345) (lf 1004413780731969604) (lf 16175194345) (lf 16175194345)) (node (lf 3162439) (lf 972888576092618788) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 1098969576328478758) (lf 286739)) (node (lf 11745419407) (lf 123155772080156) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 108858027147334) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 1098976173398556722) (lf 1206980094371930116)) (node (lf 106115288719541) (lf 8265042160611307880494) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 122610311200780) (lf 1810525) (lf 1810525)) (node (lf 141303956054201) (lf 1044956066809110620) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 12483584058) (lf 1098987168514834502) (lf 12282159251)) (node (lf 1459221259681833026) (lf 8855364996966898057270) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1925351) (lf 14965932068) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 134148203872268) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 7600923328666862616592) (lf 1564823) (lf 1564823)) (node (lf 129206509478091) (lf 9150512912042392404040) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425608) (lf 122607895986226) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 891803990382395428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 7969876236634862157862) (lf 2483134469)) (node (lf 63225878454323) (lf 112162400288808) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164759) (lf 9150666042126304673878) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 945866978798223434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 864780748316999696) (lf 972886383511928902) (lf 13892968591)) (node (lf 16845856923) (lf 7379562419573154644020) (lf 16845856923) (lf 16845856923)) (node (lf 123709890863261) (lf 122605478952980) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980598971) (lf 101165002031116) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1671235) (lf 1098999263142838352) (lf 6107144219)) (node (lf 56630687948871) (lf 1008918479200059450) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 134148203995172) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 81371108507668) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813393) (lf 1117004867438575632) (lf 10805813393) (lf 10805813393)) (node (lf 14765629642) (lf 13826097230) (lf 14765629642) (lf 14765629642)) (node (lf 1639378441600868458) (lf 97863783407666) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162419) (lf 882803388063301668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1368199) (lf 3162467) (lf 108863999754282) (lf 1368199)) (node (lf 64324987412517) (lf 117661435084840) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901705) (lf 134153237332063) (lf 8120901705) (lf 8120901705)) (node (lf 16712130743) (lf 122610311200848) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 105557613084712) (lf 1044950574619754578) (lf 5570256915)) (node (lf 1482909) (lf 113261777895476) (lf 1482909) (lf 1482909)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 16980599029) (lf 101166210138124) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129237020685) (lf 16912769148) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 1008918479602712640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1044957720237375526) (lf 16040911047) (lf 16040911047)) (node (lf 3408135) (lf 7231925398996240449556) (lf 3408135) (lf 3408135))) (node (node (lf 10773348921001831055364) (lf 8855419019271705673744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 1117010369023246422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 122610043519064) (lf 16040714415) (lf 16040714415)) (node (lf 3408193) (lf 891820483057057828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 990910671452045354) (lf 1006739467)) (node (lf 65424633258023) (lf 981902372551442472) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 122608700391436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417176) (lf 115455969452114) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10182836931262867980292) (lf 927840490224205876) (lf 972885277557784644) (lf 10182836931262867980292)) (node (lf 1441222253865320480) (lf 105565330604086) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1153045214564941984) (lf 14965620772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 118759604551692) (lf 909375) (lf 909375))) (node (node (lf 221199) (lf 112159850037264) (lf 221199) (lf 221199)) (node (lf 119310502125765) (lf 9298122889031309770816) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 12818448426) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408153) (lf 9002893894868871446548) (lf 3408153) (lf 3408153))) (node (node (lf 8486322024707295297670) (lf 8043681221830785957916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 136353267253326) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 945863680263340100) (lf 7986913395) (lf 7986913395)) (node (lf 3293511) (lf 7248412708) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 801732000385220646) (lf 1204357)) (node (lf 1071961176664227982) (lf 8265105201110486532124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 131956428636256) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329415221) (lf 972886377539240006) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301739535) (lf 3416479) (lf 9003056040948131495986) (lf 5301739535)) (node (lf 105565532897460) (lf 1117004869451841582) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725987057693) (lf 12818677772) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812229816) (lf 1099000919389798492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429905047) (lf 1135009371618508858) (lf 1044946171204337738) (lf 14429905047)) (node (lf 1459221259480481796) (lf 138550679928886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990891) (lf 118753631862820) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 1044956066809085964) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 918844284810625040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 131954818023496) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449976939) (lf 1004411580500721714) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 990883183660941348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 972868784883367974) (lf 4630814725)) (node (lf 102816619602099) (lf 927847081589604392) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 9150666047623862812768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982863540) (lf 1004423676739420234) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971784716) (lf 89620666974236) (lf 111063023091786) (lf 1224996691971784716)) (node (lf 1581243) (lf 8265006135112823734324) (lf 1581243) (lf 1581243)) (node (lf 1008927827197264028) (lf 122607895740436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16846250171) (lf 81371108376588) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 123158993854560) (lf 990910672525819992) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 860285396503117862) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 828753600833699860) (lf 17248952513) (lf 17248952513))) (node (node (lf 1008911880453062800) (lf 8043708236831480463376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139655) (lf 1080977173957705806) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 107764488331332) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 1044932977064558628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 127555697705002) (lf 11208417415)) (node (lf 12416622771) (lf 138552156323880) (lf 12416622771) (lf 12416622771)) (node (lf 136903762043081) (lf 12818087948) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 12818677840) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 117658683621416) (lf 1098997068683182168) (lf 10403094675)) (node (lf 1135012671697354908) (lf 119858847760436) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 70925010313305) (lf 1004423673115541524) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249050845) (lf 972868784883023884) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361557) (lf 1135024764781297750) (lf 10537361557) (lf 10537361557)) (node (lf 44535120453701) (lf 113262583201856) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 8560090972305744085012) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 112160655343644) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 1117012568046501978) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 127558315606120) (lf 62129856913489) (lf 62129856913489)) (node (lf 3522881) (lf 990899676335603748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 891813893235064882) (lf 2885804043)) (node (lf 101717107957927) (lf 7379508373079091216430) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 111057050353676) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554745) (lf 990910678095855704) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966516703378) (lf 837769597188259894) (lf 7969939303522319876164) (lf 98966516703378)) (node (lf 2105537) (lf 918844287360761910) (lf 2105537) (lf 2105537)) (node (lf 942181) (lf 12348809252) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 134152767569932) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 95667175669776) (lf 778255) (lf 778255)) (node (lf 128107668906181) (lf 927853686846767176) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487591464) (lf 118760074313770) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522841) (lf 1044916484390387732) (lf 3522841) (lf 3522841))) (node (node (lf 162734700568612) (lf 963882480913006620) (lf 162734700568612) (lf 162734700568612)) (node (lf 12470404365078690807826) (lf 8265123242996786741326) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896947) (lf 990899676537126980) (lf 7986896947) (lf 7986896947)) (node (lf 3195211) (lf 990910671452045348) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 909828290939273254) (lf 1335431)) (node (lf 12953444497) (lf 11677319208) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151126) (lf 138554572243056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389300) (lf 1044943972181205062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301985295) (lf 3383707) (lf 972885284000301124) (lf 5301985295)) (node (lf 136352328261814) (lf 123156980039726) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567320846489067548) (lf 134148203995148) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315))) (node (node (lf 153933775552532) (lf 1080969474624847936) (lf 8560280153176907939914) (lf 153933775552532)) (node (lf 125907840311429) (lf 8855446061760190873654) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 127556167467044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 81366679322644) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 8265042144118633463824) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 8855401035659521736776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960523) (lf 122607492530226) (lf 7449960523) (lf 7449960523)) (node (lf 3522857) (lf 12348375076) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1098969576328790054) (lf 1105927)) (node (lf 133603213631667) (lf 112163608395816) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348809) (lf 14965792804) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 122609103372362) (lf 2023543) (lf 2023543))) (node (node (lf 1225023081257508878) (lf 864780749122306076) (lf 1098989372101787722) (lf 1225023081257508878)) (node (lf 1532061) (lf 109963242962996) (lf 1532061) (lf 1532061)) (node (lf 1135030266232406172) (lf 891794096455729172) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 68727732084845) (lf 12348325900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 14362001443) (lf 1099005860212736104) (lf 12550627467)) (node (lf 127007486189767) (lf 7600959383852160712768) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 747678909252026388) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 117657408552976) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 14631403610) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 122609103994954) (lf 16175194347) (lf 16175194347)) (node (lf 3522871) (lf 111063023042596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490069637) (lf 3178861) (lf 972885277557686314) (lf 13490069637)) (node (lf 16443154611) (lf 1080977167783411752) (lf 16443154611) (lf 16443154611)) (node (lf 136354006221000) (lf 122606686879756) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440393833) (lf 134148203995216) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 138549404860456) (lf 134152767570028) (lf 14161207443)) (node (lf 516143) (lf 138550545711156) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 81371108990996) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056879) (lf 134148203560972) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 1135039058432458864) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874311) (lf 117660629778496) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243881) (lf 12348547114) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490065) (lf 909828289731313684) (lf 3490065) (lf 3490065))) (node (node (lf 56628003266567) (lf 8264952078723155656732) (lf 56628003266567) (lf 56628003266567)) (node (lf 53331750363153) (lf 1135030265090900064) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132323242088) (lf 134153237889140) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 108857020432420) (lf 3227973) (lf 3227973)))) (node (node (node (lf 111061010333835) (lf 3277175) (lf 101167016017970) (lf 111061010333835)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 14965932044) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 1044953867785855064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 12215148598) (lf 8560280149878373056580) (lf 1237015)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 876579) (lf 122608700391460) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 1044942872669356044) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 7600869285471334072336) (lf 1319055) (lf 1319055)) (node (lf 1044953874296258756) (lf 1008918480139583560) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 127550328922154) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 972858890620960788) (lf 3490077) (lf 3490077))) (node (node (lf 10994736874783047434250) (lf 1135019266753396764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 9298167932724164952142) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 107764958199876) (lf 16577896691) (lf 16577896691)) (node (lf 3342667) (lf 1044956066809085988) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 801731996492840998) (lf 90119)) (node (lf 11142112669538808283150) (lf 8855364982673246896156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 131955757547606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 1099000917779185732) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206973497100812292) (lf 3473785) (lf 972875381953134642) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 118753631862796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 1098997069152944216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659603) (lf 1135007172595253302) (lf 972886377069412422) (lf 5838659603)) (node (lf 1663171) (lf 1008918478931623990) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122609103093796) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 120952453726220) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 100065222246416) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 8043708267617806041160) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9150666052579048063176) (lf 134148203995178) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490079) (lf 801731996492808228) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 101166210711590) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1080962874132037672) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8855446079352376918102) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 1099000917913403462) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 105564055560256) (lf 909835988728627270) (lf 13892706443)) (node (lf 11585104751532957843482) (lf 918834391621746740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733389981) (lf 1004393986301149204) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599027) (lf 81366276538380) (lf 16980599027) (lf 16980599027))) (node (node (lf 153937533730836) (lf 1008916278633300040) (lf 1098997064119550032) (lf 153937533730836)) (node (lf 1026932878448541828) (lf 927853685907243066) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 7248535588) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 972858889278357524) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 981896878617214992) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 8855446071655795523656) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727060930661) (lf 1004423675128807474) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 7248101412) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9666409167489918418951) (lf 3490145) (lf 1044932977064558634) (lf 9666409167489918418951)) (node (lf 8929061901273685835922) (lf 1080973869248479272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 118760074371160) (lf 8120901719) (lf 8120901719)) (node (lf 16712130803) (lf 118753631862864) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 1134996726765027356) (lf 12348915792) (lf 1543675923)) (node (lf 1581213) (lf 963882482523619380) (lf 1581213) (lf 1581213)) (node (lf 778319) (lf 81370236452884) (lf 778319) (lf 778319)) (node (lf 14020102025499227619420) (lf 7248052236) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 15033983072) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 927853686309896256) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 1004418176765280294) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 1044916484390076436) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 138548129792016) (lf 55528894308389) (lf 55528894308389)) (node (lf 1071978770998051014) (lf 981902380201885782) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 122609640865874) (lf 16040943791) (lf 16040943791)) (node (lf 3522875) (lf 127555697704996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13422952582) (lf 3342701) (lf 127550328799274) (lf 13422952582)) (node (lf 16443154581) (lf 16107044904) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 14966784012) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259515496) (lf 1004423677276291154) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946329107) (lf 819754099167117364) (lf 909834882237677636) (lf 1946329107)) (node (lf 1581121) (lf 102266795671606) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 122606686879780) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 974959) (lf 111063023042572) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 8264843985735028801552) (lf 270351) (lf 270351)) (node (lf 57730333810761) (lf 138551351017536) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 122608700391466) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293461) (lf 101165002752020) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981531652258) (lf 8265006121918684200988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396716465226540187664) (lf 119860592590926) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17248952553) (lf 107758515519556) (lf 17248952553) (lf 17248952553)) (node (lf 3211591) (lf 118753162035236) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 828760199111524390) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 131951865233436) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 131956025983066) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 122608834707526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 3219847) (lf 8560262125584258891826) (lf 1171471)) (node (lf 136901614297269) (lf 13691633710) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 127556167467020) (lf 68725987057755) (lf 68725987057755)) (node (lf 136904835801273) (lf 1044957723861254236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 8560262136579375169606) (lf 14429642899)) (node (lf 1459205866317692932) (lf 117659958689846) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1990887) (lf 115455096930340) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 990910671452045324) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 105562780467216) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 117661166649416) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465800) (lf 882810542271004722) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227941) (lf 91264834125860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 882796793678037030) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 12214255656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 8855446081551400173658) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 1004418179181199434) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 10939924496) (lf 1044943977549987910) (lf 7600842263877932630150)) (node (lf 138001260109979) (lf 918839889179967540) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 801722103908155412) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315739) (lf 882786895388639244) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959644171) (lf 1671363) (lf 127550597431376) (lf 3959644171)) (node (lf 47834057990151) (lf 113262180548666) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 134155384815652) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 1098959680723779604) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813469) (lf 1135019265948090384) (lf 15100813469) (lf 15100813469)) (node (lf 120960038027460) (lf 963883583645859918) (lf 120960038027460) (lf 120960038027460)) (node (lf 1639378441399517284) (lf 122607492759602) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277107) (lf 891810587452260388) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1630343) (lf 3260771) (lf 111063023042602) (lf 1630343)) (node (lf 64324987412501) (lf 123158993305640) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 105013292728332) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880279) (lf 127556167467088) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 109955994943523) (lf 990910677626093656) (lf 5570453523)) (node (lf 2072757) (lf 8265069185507607035956) (lf 2072757) (lf 2072757)) (node (lf 1827023) (lf 972882532805312532) (lf 1827023) (lf 1827023)) (node (lf 16980599005) (lf 882796790993436684) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164982626875818004) (lf 1008923975214694486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466154191170060422) (lf 1080976073640771648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 105014501408806) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 7305712375291212873748) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 8855446040869469945872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412361) (lf 1135024767532761174) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 122610311954524) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440961) (lf 107757508788260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812045835) (lf 3506545) (lf 1044953867785797674) (lf 1812045835)) (node (lf 11437260579116744491030) (lf 1080987063388209192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825607806998102042) (lf 108864469516300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872528070710125199448) (lf 122609640243282) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 99516339626117) (lf 12080144436) (lf 1044942872669454404) (lf 99516339626117)) (node (lf 1441222253865320480) (lf 7896071254737473241142) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1153045214564909216) (lf 122607492284452) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 115457138689183988937637950) (lf 120958627840012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 1008885487810969616) (lf 778267) (lf 778267)) (node (lf 13490512069) (lf 8265123235300205346880) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 6375997482) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424537) (lf 9002902902068126203924) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 8265042150715703230492) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026216531) (lf 8043744299713359953998) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251)) (node (lf 3342663) (lf 134148203872292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 9002812839971183280166) (lf 1335429)) (node (lf 1581231) (lf 8265123215508996046876) (lf 1581231) (lf 1581231)) (node (lf 65426781003799) (lf 136354475212896) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867109) (lf 1004421477447696454) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301723147) (lf 3441021) (lf 891820490707484740) (lf 5301723147)) (node (lf 1116998273120780468) (lf 113261375242286) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1567320846489067610) (lf 7248535564) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9187586568371679461560) (lf 127556167499880) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 963870385950048390) (lf 12885426211) (lf 111057922818122) (lf 963870385950048390)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 122610042732580) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 1099005860212703244) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 7600959357463881646096) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 136352864600136) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255283307) (lf 1004413779524010034) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 91266713174052) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3277149) (lf 990883183661285414) (lf 1220741)) (node (lf 100617462112403) (lf 12885426216) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 9298240000213807661152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117027414004498612) (lf 1044946171204460618) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389081661512728588) (lf 85766403588124) (lf 972888582535184458) (lf 10035389081661512728588)) (node (lf 16980123835) (lf 8855301945472603127860) (lf 16980123835) (lf 16980123835)) (node (lf 1135030266232520860) (lf 882810540257738772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 1098959680723648524) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 123158993305667) (lf 1044953868054364248) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 138550948364346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1004400584578973734) (lf 15638241477) (lf 15638241477)) (node (lf 17248821441) (lf 7231871355800711905300) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 8265069165716397735952) (lf 1335331) (lf 1335331)) (node (lf 61028331806791) (lf 1117005970976735310) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 122608701341764) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 97863783039012) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 12348915754) (lf 13355901063)) (node (lf 101716973740181) (lf 13825065000) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 6375637004) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577650871) (lf 7248535632) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 119857706909736) (lf 120958627971164) (lf 12013707411)) (node (lf 532543) (lf 123157382692916) (lf 532543) (lf 532543)) (node (lf 53332555735073) (lf 1044916484390510612) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980549853) (lf 91266713174028) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506572230805) (lf 1008926174237950042) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 8265069192104676802624) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 801722104780570644) (lf 3326221) (lf 3326221))) (node (node (lf 56628003282983) (lf 10469310492) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750412305) (lf 1135026966556016730) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186217) (lf 12819300460) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 1044942872669356068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 101167015788594) (lf 5033517067)) (node (lf 101717107957911) (lf 98967723868206) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 122609103093772) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456473) (lf 990910671653404760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966046916740) (lf 864791194952532022) (lf 8560235113882099269700) (lf 98966046916740)) (node (lf 12953526433) (lf 7600959378354602573878) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 14966784036) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 107757508788236) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 7084360451406527102992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 13691846728) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 122610042732586) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391773) (lf 81371108868116) (lf 3391773) (lf 3391773))) (node (node (lf 32438747488267) (lf 981896879422521372) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512451469747699730) (lf 8855419053356566134862) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332435) (lf 1004423676336767044) (lf 8255332435) (lf 8255332435)) (node (lf 3244363) (lf 1044953867785797668) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 101166210482214) (lf 1204363)) (node (lf 1581201) (lf 900818886352863272) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215052822) (lf 138555109113976) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681396) (lf 1044957722384859206) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 9731956875) (lf 3408255) (lf 990899682509815876) (lf 9731956875)) (node (lf 136352328261812) (lf 131953073193006) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709890977997) (lf 134155384815628) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615707) (lf 1099005867393450088) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261056276323024916) (lf 1116998271643877440) (lf 972892974139195472) (lf 1261056276323024916)) (node (lf 1026932878649893058) (lf 918839889582620730) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 127550328922148) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 101165002162196) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 8855337954478412857360) (lf 6509830173) (lf 6509830173)) (node (lf 8634004080183119200394) (lf 9150548940839411433544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1004418177570586674) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 107756703268900) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9002956955159259398182) (lf 2617368583)) (node (lf 6863008549520194945170) (lf 927851479636181032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 14966784063) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 1098989367538212938) (lf 8121147479) (lf 8121147479))) (node (node (lf 1225023081257508876) (lf 10940022812) (lf 115461069619280) (lf 1225023081257508876)) (node (lf 2072763) (lf 8043681235024925491252) (lf 2072763) (lf 2072763)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 107756703219724) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 14362632278) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 109964048269376) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 9002758786880050085908) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 119856431841296) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 15034056800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 12348686399) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 12348686372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9664774276) (lf 3195245) (lf 1044942872669356074) (lf 9664774276)) (node (lf 134702322573461) (lf 1117005965339246632) (lf 134702322573461) (lf 134702322573461)) (node (lf 1117015867454570696) (lf 12818137100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440393817) (lf 134155384815696) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12013756563) (lf 138546787147816) (lf 891820483728162884) (lf 12013756563)) (node (lf 1581247) (lf 8265105214304626065460) (lf 1581247) (lf 1581247)) (node (lf 106390194929471083827036192) (lf 122605479493652) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056863) (lf 882803388063301644) (lf 1056863) (lf 1056863))) (node (node (lf 14832378013) (lf 1135043456478969976) (lf 14832378013) (lf 14832378013)) (node (lf 57730333745223) (lf 119859653066816) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 12819300394) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522833) (lf 101165002522644) (lf 3522833) (lf 3522833))) (node (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843385361) (lf 1117024662674407536) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 134155385372788) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260741) (lf 972886377069330468) (lf 3260741) (lf 3260741)))) (node (node (node (lf 15944059559947) (lf 3375481) (lf 1098979476094484530) (lf 15944059559947)) (node (lf 100617327796375) (lf 102266258800686) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 115461539381260) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283609) (lf 1044957723592818776) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 188435) (lf 963870386754863158) (lf 9003002007648207601732) (lf 188435)) (node (lf 614467) (lf 8855337975369133785142) (lf 614467) (lf 614467)) (node (lf 942115) (lf 108864469516324) (lf 942115) (lf 942115)) (node (lf 2056415) (lf 107759387836428) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 98965710602256) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1080976074177642568) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 127558314950698) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 9002983966861419020308) (lf 3522845) (lf 3522845))) (node (node (lf 10994736881380117200906) (lf 113260167282716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 9150666037728258162766) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 107759388057668) (lf 16846332147) (lf 16846332147)) (node (lf 3359055) (lf 1098999263142838308) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p34048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e35487250e19477618284cf099a0d428ebc73723ad476e33c868b0e19476603b81fc8f5b22343d651d7899206cc2775105a3ae14c42969104a3af3f642948fdaa3ab4754878852f22654756294852b21e5474e071840a84e30b6c138513f85ae44fa8e8c30500a602b41a841e98382016410781e8a39f04dc09a839c87ff0ffc5f351cd87c20f544d051cb8f961e9644e87a4a39321048e3c8950eed471632090ca8d531aa4353851ca38716842e751bb838207a28a6c1c1229902ee0b680baa36704b423651b18b6e17828bfc4cf015a45fa8ccc4c1035644fc26e90cf8fa6211e4248846a1970b6c0ea85b7041605c413948578d4a04c4152481789960b8435b870c8f3f183407182428643140419085ae8f2f093c06480ec8e7b149c0e7469b8a86011419c40238046434429b909d0a6a434c8d88eec8d2f1a6c379869689ff13dc2d541d190c21e3a0e6c81d113a1daa0e5c6c30b5d008e8cc90d50a16142428385031b92072c00c801f00d6008c27c84fb09fe17bc2f890cb20f2073484e8fc321a6414c776802d23661e2c39e87970f3e07fc0e882a12046091c0f7826b03c20114856836f069e10ac21482888e931f943ec41cd861646642ac853a8047434c7e181cb2332156428f81b90a76073417f859900460dbc86090ad0bb214fc2d587458a020c8642e888d1099008e2cc8022839b15648cc853b21aa147c85b8eed005a073481181d10f3e1cf43c591b32382093483c41d18396414c2cd81b900d60064285850303fa08040f441cd83963bb401690530b3615648cc853b03720064009851f0a12140c2a081ef228a1e2c39e884d0a020bf4856836f069a0e3c19041cba332435428f850b0a1214140e68fc3037246ec3a4909d0072434c01381cb1ec600c48e181d12046150442b878b0f221cf43a2884d10ea46b4867881705fe166428041d1a33243540e6850b0a123f0c8dd8749213a00e401391c303963d8c01890d30372147c282850303d2414c100859b03a21e2c3c8873d0e8a1e7c43a81fd235a01dc8678817a16e0e9440b51c38bde17c486580e320f146b63618622902f205c1d041cba0a63f0c0dc919921aa0734285850923761d2484e8039004e035c83c85f1018a147c86991ad03961e2c39e87ad045e09ac06c90cb109a0c04281859b0a0215040f59022839706e40e551ad9f86073428585031b9237340f7902303d208348d651c1837200b40e851bf8bb246f62cc85aaa377142c2848251049a3d8c83c803701ae009a3a4cfc3006a0bec0dc919921aa46ec01b8f6323421f843a48793233946ee7e18035039a466486a851f0a16142401391b90fc21d243c98035037207448ce824d1ec6035c83c51b985f60c5239fc59b0b5507360e68fc3005a3bb20e6c73f039a3f0a8d3c3110b5e468e3ee886190f621820e6c04d204606ec28f81cc90af06ec28f8fc3039b07bc0e6473f9f86434c02790ad009a408c0f7851f0e7e0d74860473f8f1a1cfc42b804f215a14fc8d18570a33346648d38fc30a72427401a82fb0372434c28f850b0a0645140f79023009a07a482982010b360c4c3ec873d1dda1e7c03881fca34b46943cf51ad8a16142401b80272302030c02f51a78a72469c84e51998f261d243f08fc30a72427401a82fb0a3e0c4429c909d0a6a46b240bc81710ea466431186c3219d46de3a288750c4546ce29b90d10372147c28585090a0e140c6e48dcd233a45140e88f6303de092401d80d720460914121804d04fe07a41548027014a06540ad80f0a3633f0c01690d50372147c285850705f60c2c29d91b3236246740e890791ec6092406b82450542414c038859b236b07fc3cf873d0fb20c528d9c2fb0a3e1e4c3a487e1062946c60df851f0a6a3f0c86a824d03a146be32b8115050d46b686091ab86c643428d4c1b903a1469e1b190c08fe71fcc8d2c88d0fb1468e2ec90c08047434c29b90d10a3e140c03582ff2182176401185ab22c60e1a011c02300320ecc1da834d2159468629780330629467e06580eca33b14c412881d0a337195c08a8434a333118c23890cb060217bc06583f88ecb03b43c888690ec9465e338867d0e1946560a6808ca327041431f9191824a19b4444c773109222228c7c37b00cd463616d81030c8209cc33680fb8f6e227443f40f58d56121a034c0fb002a03d2033c0690022019a8c5c4c909dd16c633b86890e1916b62a5827b00aa07aa279c5b109e616b28c4d18101e1461e2cc85ae86eb0c0c1ba8324a30b14742e785ff0e19460e27b8570a30303540698194a2ff17341e5516986060c82002c005000645a28bec4cf07951fb641e87eca2f722343f9517986060c9a3f2c73d0fc945de06b80f6a2bf0c0c8af5175911a1e7a8b9c7e70fe945c6178829ea2df1d1440b4001800a00048b6c53f066d45ae39f88568f5f1d143d747e78e7e1f9a8b4c599070d459e1818324a2cb16bc8b1c7f3111a21728b0c7130bc1457e29c8326a2bb035c07c47fb8e921fea8adc88d0f2d456606c80f8a2af21143adc86d0eb545560d68162a2a7043c0898026a2a304440868026a29f024c05e514d80b207aa31dc7bf113a2242177c2d705dd18d631d85070c69452e5ed84411799452609a81370741451e13a8298a28b06e40e6514396fa0f844ca514187b60f445d9430f85f60c3a89fc1ab05d9) (ReplayFast.packedGroup 6 0x2f290cc1af2315481e3f08780a3cf01240258194a3b31d1c3c051b382ee21323afc75f10e146b62e083cca34f14bc91e519d8b8217a28ccc33b086d465634f886aa327025405e516d8f8e212a875c0e30c1a0912451c011003603e2450c6c70a521b22109c2e50425227e0de921c913b0bec8d3489b85c643aa44ac1c12431224e2239192911f00ac8ca488d8a5246b20e5c5290395221616b919890fb132c9184327860e0c9a43dc2dd240d21d626491e685db0b5c176431585f60c52436c59f23b121ae26191b290930bf48b6483d8062467239ec1b90e791e5e0198796839306e40e4420985ba08220ffc1bd03fd07f60de81fc905f069c8a744dd89821372199c2fd06650ce617e833884e70b6c13941e1837607820efc1bb03bd082e16e820a840f0b74103438785fe0e1a137c2db04dd073e0dc81ce83f706f40fd4233837e08ca118c1bf04610bae16b82ea85d30b5c17447d780660c3a186c2fb06190fde18083f6866b0bf419a433785fa0cda1f9c30107e50fee18083fa87eb0c041fa446d898611b21ddc4c707751d863eb87608fab1f5c3ea47c78fae1f1a3dec7d70f791eae3eb87aa8f3b1f5c3ce47758fae1dd23afc7d70ebd05de42481768efb21243be48039092200a3e4c849105d1d76424875c8ee721243b9400f8f92003a3cac7c90f291d5e3e487568f671f243d94747907a1d1a41cc83d1071203e41e880e8eab20f43aa4819907a2062434c86d10d51e6e436879a81a3221406847b5910a1ed240fc885103d1fc644287f090a72254449482b912a20aa3e0c8950f811e2644e87888e9722743a54829913a20a240ec89d10391ffe44e87fe8f7f22743df47b7913a1eda322c8690c8921464348874906f21a441b482790d2209a41ac87b1069202e43d880a8fef21ec3fb475390f61d4a412c88f1049202644788088f0f22343c3473b911a1cea409c88d10251bbe45186ee909f227c377484d91421bba3c4c89b0ddd191643e86448a03213c2804787909a14023c2c8530a011e06428850082ef1e1c0bb47618f1205da3a6c78502ed1d2e3c0817681a31d8406840478e9a011a007c74b001d1d1e3a3800e8e871d0c00747418e82003a39dc73b001d1dde0cf84c109ba210444a87770256053c44986a10d8e20fc44e87bf049e0a9292bc3b10741495601d9178854b0b6415242a785b20a9a237c4c308dd11ae261846a8837131420d441d898a107220fc4c5083d0ee626383b8877f131c1df43bd898e0ef21c2c2ff07090e2617f838887070bfc1c143f986020fe226dc4c109b5136626084d8864b0c0c19240f5899603d2277c4c909dd48460e09210a4370c2490d51e58352479289fc723227d473e18391cea3a718348e951a185f64682929c52d2381215e16c88568d370bf434d43758a6e0dd210ac2e504290c8e1818322890b132c242431f86060c7a1d1c30707450e76183839c87370c1c1cd43c9899e0f221e3c4cf078d0f3626783cc850b0b8c142428985c60a22145c2e30515100e184840285630b8415841eb838207aa0f3c1c103cd07b60e081ec847f070c11f42438386090a205c30908151016184840483cb07040f2434f860a0d3a21cc4cd087110de2668436886b133421a428385c60a0a143c2e3050d091e0e182468483070c1204245838609121a8c30506a10d36182834c86930c141a4434b860a0d2a1cfc307073d0e8618383a088130c242044431899a10c2219c4cd086513ae26484ea8917132c24544878996121a244c4cb09114526183914889d3132427444e78992139a276c4c909d902a618280a8a41f0c24907519b899a466a3cfc1c30f3d46be17191ae8b5b07042d652518076457a927c037242a03c2926c16100d1492e090924990861dbe442876ea48f17647df41e98aaa07a23c1c78302ed49160198312a48703b48f68312a48314d42c4923f8a1e18ca3ccc8850f311eee3dd8821909220823dcc8850f7148f6310923b86261f8443b52398aa6152c34942138e1a084c0ca40a980b215541a840a581520294013431385f60c4a91bd22f0bd1101e1848406a46b0674919c12b029d48c609f809f03291dfe3eb877ea44306ac91044df8982137a192c039064948be2df85bd0a39220e4428882a45b152c2c4522b809a48a601b805ea44f1eb43ec52258de61bec36c44078c1a101a911c4cd0ca60d0421b440781c6101a910c4c10e46136c86782eea43f013402f521d8b3601c428081fd10a61e8e3e487a2864f0e94193521b81b2102290cd20d2421485e01b80f3242b006c02f5213899a132422d5211809a07aa907c4cb099a100a906c5530a9e1c32117c1bf045d482e1848406a41300dc03250eb8512044403250e5a1ca43ac1da90f2a40f024c10552058e22186436351f9a3f247fa901c5250ae548062e585c70a3947fe0de807103fd13be39984eea3fb11345cd51fb888e11042228ba8a3f345d43a751f78df61bc434c51f58e261b1a8f9c02f062b14ac18a51b58a56166c17d81bd00e200bc8da47e1907a1f823b3c83d0ecd47c62f385e50e1947be36b8634a3db1f8c3b4c7c90ed147ae286850f0d7145362aa914ca3d31c0437e86fb03c60a2c0c582148797132405183caa3cf1cdc27642ed8e2e0bb28f2c4c10e3e0f8426e431185f614ac18851e38a5a166c0de8071238207f48f0d1750f15)) (q (ReplayFast.packedGroup 6 0x4f0e2cf8386a7831cec3c581cea2971034223914aa77f112c61053b98a46093c9dc53bda2de1faa966c527259a1cf29ddc4c7013a05da9dcc5f119c94ede3c587e510914ed640c8792a767161434853b186de0c929c0d1b927021f8a9d7c78b0f261e3c8bd875510c20e1c04383d90b554eb629b9254a75701cc9d4c7930eaa022a9d3c74323514e8e29f8332a70f17642d5535788423556027834e9a7301cc0454d358fc246e2672c6650c41316e672938718b53296300863098b7316c6aa935704c634e262dcca519ca4d5c1248c5b006246a43c88851274532962f88ca51a694e8e9d18d38a74b14dc18f53a3a6ae092417182df0c42196c14e4d4f85c20b8c6a2c0e30c1a091a698c379063d329617082e30bd617bc12380e31a89316e62d8ca526ae353c9d18ce504ce3554298825b1a6a092492993a50f1e1b0c43085ab1a62494c3c987550f1645d401691e323fe01c49cd82a30b6e021c0cd887b029e1df43d4437580760dd29d2d3a319ca4d5c124928ca747166c69841c983924e863c98755010d4e7e23884ba8f571eac377539d8c0609029cdc07101154e662cd91fe8ea71d4c3c7538ba716073a3ddc7bb26b54e5e29c8324a72b17ec06783f6a72700dc9c8c0d901ed4e3e29c938d86ee0c929c5c621271321443c853878a5a353a9bfc37926fd4e162f88620a707188443c93818f2a46a2970c0b125c14dfe29b8324a6fb180490d537b85c60b7c14a535785c60b7c14a8d3897170b8c1728b89809a07924cfc44726ad267616c86a10f11265e4cf899717120f644ce499787c20f544cb499f933e2e2c1eb8ba6a6f300d418692a7228926ce9bc83dd079e26ca9bcc9c907a62fc29bbc40108714b4630592d0a6eb1a8436453739ebe43241288fbea6e31bcc21b536f836213ba9b6c18309150eee04e83ba813f027c0508026a6c71cbc9b152eb8e524baa937d26f05dd4dae09593698d420a9243ac1b310e94d9e32a828aa6cb1c5424784dca6c706bc27553618362462a9afc72326bb06a41ee84dea6b7190c0858272a6b312540a85357820a18fc20e47c38f721f0a9aac7c1109d1e163ca8784a6a714cc18945918256164495f4237a2a2009c11b82868ef721a43bd5339892630625c6d33907b60f545c6535187b60f3c50349f187aa27c29a7c1030c8209ca8fed0d90cca43728fdc447180930a68fd91fd18512e7e2248b9ea4d715a4935534d822a10e2957c1a5255d4d2e0d28124973f11042258b9ea693040c9a053478896452a9a2c0e101ba06529a1c449172d4d0638d81a508964aba59cc6a10d3e2ce299fc1a305d94cf609b839109114cee5f683d713894ce65d583cf17fd4cde2e680ad07994a260539288a637042c98d533582b64602999c03b01ed0a9e15393318f821f32997d1cb04114a6e352929a8f8b26b45ed83e117bd16463e281508b1f163c2818590a4f7024c93d877a8177066c3ae877d01754cb60d484c1017a1d643ad874b108a046426f532b82d60472994c0eb0332053a3bcc69f0d91054e3bc8152a64f1f140a75325821a0a0a991c10502ed4c861148856a63f035c11f531d822a10da90ed21d0d8d4c6e3218270a5630f74958531987164c6295ad3170249200695a8800a4cf499c05e53198de21bd4244818522f91f163be87c4a62f1dbc3a64777892a1dda989d31308d94c5616c87bf0e960a9407e8227050d4c4e3e487c4a6230614244530f805e4c36189930b810e4c263ab87e2a60f17ac3c35305a2d61f6a95ec1af25794c0e0279208a60300dc07b52ff806e479c01352fda3ce017a97dd21d09b54be601c9168a5ef1dbc3e782eea5eb00dc979d18101ed4bc628285150c6d4bbe19d837ca5db14d431b52eb895613b2974c1af095a4af2973c1a101794b96177815125c71df43e952e18ba208923a1d2a7062512be39484ae81ff040407f822f0f5e1d0a099c133026a009a96fc10302494b760e98288a5b715ac92e52d989be492409352d78b5e4b563ab8866a5a7193c38643bb8b760eea968c6070e194b3e2dd8208a59b15cc965d16b0f194b263e9884709bd4b1e0278060a58b04ac0a852c38e060852960c4950e2a13728a7c8450eb6453a95fc12b0d420a9a95ec73309d9191629c91668a03191428052bb8e2e4ae617786c9256f214c3e652b5903e107a959c7570f0949f60d5927ca56306a422492af89be492409252ada2d6217a955c729095649ca954c1cf254f1e543f15157a2ae137a952c7a50eb14a8e177926d02494a868a88288a53f0f8493e489990e6024439d47798ef21dbc090477f8efe226294ec1310d4a0a9a94dc13108d94a662a59297809a46ea05dc0bb02a14a562e185e8a52704140925291825a124c34f846c90e321c43ea928f83464a02946d253251707442d75289871e01f2943c1af095a13b2942c1410d6e12223bac33b079a1c0c21b45e38eea20c22efc5e30dba177a941c19d25031c84177526f8eba1f4a257c4af24dd49fe3e682eea4fb1c8c17790cf09b949ee3ad80bca4f314d42c6527790d2178293ac7d510e149ce0d884eca4e3471c3b6526f835e13b2936c7730fa549ae2da85e0a4d3211c43752678ffe1d62932c21f00cd498e2dd820aa4c3152c908525f8a92163292ec0bd0ebe178292dd16f0fbd496634f846aa463214c427521d90a621028f2d1e522ae) (ReplayFast.packedGroup 6 0x35c9804e9f819a513473580c501964c0466c4d7f899213341a9947b08b239fa615d20f0a0e45e2066c0cd1bf61bdc2648705106239fc3488c2b088e34862208c1698573a7c0668dfb106239fc38286f70d22348471c86ff099213346bf83a51d1e394c74d86d909a61b0c6154d7f899213349a34d21a8f2387c26684cf1ca60ed45f6844717c9267e058805e90631324266837708b11d063a0881f8fee5062066c0cd029300bc64940cd9d3e14bc8dc87df10a203342f78149103e18841288d20903f3a7c06685ef0a5e46e43ec88130292032ca3183f68e9b35fc9cd8c928293132426681490cb6484c73f85f9889647ea0a4ccd91d3e03342f7852f23721f7c428861b0c4209240a4924d1d1d05263618e9a819b033474f852f23721f7c42887d90f5a1f8c62484cd097e132c735830923a636aca38803f8be21da429782fb049e1e5c06486230c42066409685f9046208bc249846b020620b441887b90f8e1d849a7803f257d033674f852f23721f7c42887e30ed21f643d682fb1892133426580cd1cd60c248e98dab037e17c4a3a8e8f289633641278797019218840cc8149045e1d3424a86228e9b132426684bf0996133c6108bf50216267c04b881f0e99520626484cd09964efaa3ace9f0fbe21443f187690a5e51d435d9480a77f111c9df5481899a132c18491d31b561324a2584b719b205143cb54759d3e1334265830923a636ac2f884c90c36196c601845b28e9033674f852f23721f7c42887d9102617bc1f983f901960334a40861b28c7196c2239462a90313242658c0d28ff04140d284410e2a492c26d40cd9d3e14bc8dc87d9102617bc1fc80cb019a002c1f981050fbe21443f187571892132425f84cb099e30345f39475034a1104909865b0c361254090876b0e96324c04a8084a8fb013c8ee5479899a133ca3c51b7a36e1f7aa3dd2b706ae387aa3cc04f06de0d2aa3bc6bb096e051404554758992132c60686f70e0a39fc348843f182151ce00a8404a8e3512c66c545f899a133c73f941328bd51be26484cb1426304c2488c18a8db180c122409b874a026aa35c6d7096d51a635d84b6a88b1aeca2252b7899a133c1a9943c8137132c267839d0736004c2829178812f025c04d873a8d8b4adc3625467899a132ca235465899a132c26783490696143400c83a2a7e700d49f95463a42639faa30c6030c71517e2078e1ea59f0274967545d86e250f24d9c19f24d21372412c8250fb5266626484cf099a26cc4cc8b9b07ae2e12a2dc7210b6a069c1ec9459a4ee0bba934d2690bc149de93b87d0a8af06ac391869f091e0bb4a2ad2b70d8d514e32d84c9099a112c614545181b2102a8a3c2f1228d2b7e2238adea8971334265944aa89f196c909544d8c02483aa25c0d9080951266418c63288f0c248e9544582c212daa21c251039d51061788298a87f31cc0548c5ca87b013c1a5543b820a1c749515439942650de2478a0aa5731c5c34f92b898ff14ac63f5351849e215a2fcc5f90d4208c24f8d35113e227a29f6c72d0d314c16982857090331cbc93947c19032111c1fb43318a96505a0eec07327d9011e3c38071037a45d48ff81fd0602204c39d83f907ee042404c81dd0662215c3e08046a75f01cc2cc93aea86b15241a6476390261d8aa19c72d0d2250c638185e8a85f0fdc0048338a85b1d149c3448587da1234242542b8cca113a242c485285311945de54278ca61472a12c44b177d508e0dc883ca8431484002941fa5964512a0ec073010d506e230864b08b13d461268f50a83301cc2cc8386a82f09d40f553b583724ed2a0ac5ef019606e4128883d0f161e44409885107ee1884206865b08b94ed69da883ca69b195c9a65413809e0d428b2c0730b3245941c354118a6600d48a254078c024f06238921a993700d429991b898c314cc01a91a88ecf1d9c6344c5f845e313e3d6878a8ecf31543b38c61189e317c064824b2782319413194071935503e176940d8e961f2a9e0cc5b05c20b8c1728aa915564f0453b540b84c61a1c8f752e5833a4b92a04c685052d501e299803518b606ec69acd3510794f060fb8533006a0bec0dd81d503b64f02a02c0cf0bf60fe29c0c533006a4e02a01c59b0b5d50063ea888aa7ff19a444587d505dd01d638e82ee807f06ec03a803f001d4ff628285150c611d9e3b38c5490ef4ff443b41dfa2b6077a3b3c7670a6614b46fe53fd8fc246829fdc7e106264fd61a9806698ff46e48d185aa8ecf31a49fc93f5189e316c01a8d4f037631fc63293fb193609443b3883ca7f70b84171860304b209023b3c5ef01961e2c3c9879110261d9c42883f7233e188431181990e22224a9fcc2e105c6096c98f53f78446162a2f1c5e302494fd6634803518b607bc9f9d1451a6b34d43c953f185ca0b7c11253ef8b36072a9f6c46507114fae0e885aa800b14fc2ec8004a2e7022c2499186800b0d742b84001876a00148b98000a7d314fc2b853e78a4214fc1ae85d90ae24ab42d553e5a2e60e1a62dcb8b18b54f8e1258d8aa7c3180490553df8d86461a9eec6830b0d4f6e0388d62a7b31fb43c051a5a34a0c4a9ebc88902414f5623884028e8700d43a153d380224f4600d80f68e871d0c0e753cf81f24f361698638a79701c404353c9a2d615c29e3d2cb0ae14f162cd8786a297452c9a3d3471791))) (q (q (ReplayFast.packedGroup 6 0xc4a0eeccc3082a077220dc43f0add105606687090dee133c66483b519be17a41c0c5d917d5077665f81dd198632fc0668525005e4adc1898cdf0b32105435d8380882b1f7443085250b3216a42ec8cc88703003466180cd005e14948dc87d922f601cc1c387e30eae0c2c38486f70992132c2f48cc90756176425c878117b10776a3c8cba801b03340c08189090a003466a8cc302c6077420a83811baa32fa1c0cce319aa32ec291802f23721f648bd8073030206240b1843b07020e141da8cc8870313f4291802f23721f7c42887d90fca0bfc61c84cd097e132c2328469199a0c248e98cb1037e17c4233865d0cc61e1c2ce8381109a20842dc841b083a0d6402183368b73132426684cf17e2124450044fd899a133c2a0853f194e02a465f44678be2186c3618cde882b338c66a80cd0dee1324382841483bb338c06686f709921c140ee841599a61a443328929182e124450841dd83ba33342328cc906ee1054a3c8cbe882b132c267835d076a2e1a0eed20f0a0e4e32006c4850f4600340ee84151062512c37b870509961a44233893d0992305c2698e4489af51e47094467899624f473144158f46121400681dd2896513c26484cd099610546bf8e8a882b03343328d211cc50b0633292131c65077672086ff0dee1b6471e83ad0d862f12006c7a3090a0334160944b001a0bec292802f082a07747178e410bde46e43ec84670f0e06e46834467899a133c2a0853f1a8202a470541dd805e0334292807308ce00bc0ee87f32371119e0668525289637548dc8e130fb245ec1c383b51c891056a2584151c5e16647374415890a1b047208c430f460b04006802f019a14948dc87df10a21f6440987e509fa13ec27b82fb097e1fec35184671baa382c1ac8de50b7238e41f88413082a025c1d48e53091e186c331884d02ee135c7154e5389922efa71cc4fb09ee50ba197c3f1065e1cea6f2cdd51c16310c21d84c9097e133c1998337082a01041d48e2b1766135c98b811e9bab1334267945c8ff700bc29291b90fc61d5c3ec88130996133ca0283f91b2e002c06287fb07522ec23fdc0370992132c6de8257075238ac0788bd10f0305141eb80848d8312142cc8ea509f612143d182c1001a00bc066852523721f64409846507f20fcc08380c522f601cc1c287df106e21443f1875700e610ec26484cb006e1b0432e83a917a24d0409183b50ed6207420f46c18c361884360824901e20514042849907ae02540d4915701790036a2580cd1bca381c6f785230bde38d46ea846505fe07743fc87fb22de1e0400683f89c6b133426785410a7e34f40548de29bab166470042c18f46121406686f70e0a1a441608de51c0e37cc332892908ca512c6f7492989963042160c705090a1bdc34887a3019a149401791b90fc61e5449482c10cca375401b8d1703de1cf4124824d22ee36926eac4cd099e3524054837d1c3e35226d5c4cd099e35240548e16925303347458e410e0a1bdc34882c11b5624a42878dd506520df4a294e1f806e37ee02680649bab133426794131c4d36ae74584c9099a132c6bfce7308ca4efa5cec4cd099e355c0548e2685830b04720944b099639cc49ec465182124a626684cb28a10b0601785250992132c8dc87df10a224a46088c17091e124430d8625183e28442f585f10bde09241608d9f01ae0912494c525099a132c18491d301b2102c2f5861b0c421b0c694824d1b5d1e8e1d680cd0e121bdc7498e4d0bd217645e04485819a1e8c6bf8dab090a37dc1d4802f019a1494a268e6700e60bfc26684cb099e2eec5de8bad125246e41f783f107021f6439d8787007a0cbc5ce44859b561bfc1d48dd50a4a1214a26893d1cdd3756a2686ff090a37ba6d5ce350992132c1d78bbd177e123c2488bc505a627ca6bfc3ad24a1348623284c90996133c5f38c0d1a42134c1da94791c2d348626584cd1806392420794791c1d1e8ea268181031233546618163199a337c290859903ba1ff48bd87a30f2a21748c386bb195a328c9cc92530542092464982d499b3149c8e04c9385e232d2624d16b0add24f601791b90fb21f8c3ee917b0eae218449e4b9d8a7a477470d49438c06035c12f8244927b01cc2cc838900e645ca402d39b26120c523a6cb9b07aa2e7208cc40f076a04620a4c1490992133426acd211811052626484cd0bf1046626684cf17c903360a48e8f023237ec066944d1cd61324266938f28f239fc70f8e530597103c2698c04829304646fd80cd289a39ac26484cd0996133c36b84b3074a394c71c81491cfe51e470f840f076a2f920a4c0cd09921334165411989aa052408c44d58a563a6a08cc0cd0992133408c82cb88b61a1c6ea411b808a150c19b41199afe0c4c3f187570fb20334a268e6b0602312426484cd097e132c2678e7f023230346028be9128604141f883ef081e025c1658cd90236517c286853d0f0e0e042dc8e39077e0e8c402806b0ec2324c096808a85971c1437b81190992133473f91fb182e1a643f18757019a09941658068823339fc3f187570fb2132426684cb0882300c08c8c0b091e3a3c25b82cb828a1d3208cc441099a112c60484cb180624f42678be5034a204c066944d1cd60c0462484bf0c5a2b4c74f83f7012e17ec6d5934719b204640758a090dae0b2c7478b5d08ce1354a0682eea68f) (ReplayFast.packedGroup 6 0x339626684cb0bde17c470991d31c69158e2ac8e8f1a7e2e7468182510a4634d46f191ff1b56339443c87950ac534d601881b91a6939fe2b686208ac706e441e85628ac30d4c032455f8ac238d42af8e2a8ac351f469f804d031e1c141138561050e07aa2b0d47d1a7e484494b8d030ac600c41258527040234fc7058d6b00e246a43c591750f5a07f427d856088d3156429e85410a7e51f42348e8e8abf51f48c344698a8214fc2af853d1a7e11a41258e3522e638aa71ac4cd099e39fa2b1c5591d1d157e29f85410a7a3a7c6d5855f1c6a158c69f91ff86ee39ae01c8dfa8ac71334267836d0691158613582751b2a0324117455f8a7e150474f8dab1cd613c427c8469195a00d45ce855f247a0c4c2b092a88abf13c427c855f0ac64e2a8fdd389039d3a7e382843b0ab21bdc74f91dd8d2205228c3cd3f22e70134a0b4e9f8992133474f915795ae11045694e9f84c639aa74dc7090dee17a2747c0011c1539fe6ca80a91a6d39ae2a0853f1c55384e26684cf1a8e02a47094e5984ea38e617882949c5713342678dbb015234ea705c4cd099e50fa6f2c25722ed11a626684cf08d1360e0f79144995b1a1c9094c53899a133ca1e4adf88962b7a624c00118a524f642a856e8f470d7c1ac8df28b3b1f9434d41dd837a14849e241cba5ee0482000c0010396328a000c7a30396000406687090dee13240ee8d1b0b3a345c2f48d0d0bb2134c60a459d819a33b40ee8d1b0b3a20c467e459d8b3601c429082fb005e24f4697944b1a2247cc8da87d90fc61f7415088130eae21844a1808b0b5e33bc249940483bb33b404d8cfd005e14842ce859b00e200bc0ee493d85f64fbc8d191f28ff7166c9f347a3839634a22dcc5ef0c41072e00080cd03961fec66f85b90f46512c73745b9899a133c2a0853f0b711e8e26584cf0372149c6568c490b260e8c00f8013127a00b426487a3228a1e4c3c6875522d64f2c2b88e591ae30f641f08be88f4700b40f78d53245602c43d193ca995b00b4293874f0f1645140f78d532456324e05893ca98930c048ba878723fe17ec2f782a11b5e250c752493d86a65194711835d1cb11fee3fd81cb0b3601c401680cd0a4e1c2437b8cc9270e17a442e886522ea1d540fe93cb040202c464982248ff7072c00087fb127930ce3f18757279524f626584cf073614141ce801f0026033438486f70bd2166c01685270992132c49e87930f1e1d54430939b270e16bc0a286bb0972312249ec59b005a149c9298249186624f4656859c986721943aa939b028a03c249ed38724aa37a23fdc1cb0b3601c401680cd0a4e1bdc38287fb028a4e6c3a787570eaa45d43f188670f2607f49c385ab0b5e451492982010d7607bc2b58249062637a46e28d4305e2013470f91bb053e0ddc18b850f0c721a423fdc1cb0b3600b406685270ff64e6c3a787570eaa45d4433879327324e1c2d7925305421aec1248dc505e20b523fdc001039603343fd859b00e200b406685270e121bdc26484cb0bd231242ec938710ba21948ba875503fa4f2c10080b1044a0b241788dcf127a30cc2488c369893166c038802d0a4e39346b8885d10ca45d43aa81fd18924f2a6b8c59b0992132c2d78cd5892612546064cad8b3601c401685270fb21f8c3ee91750eae21840fe93cb270e312610080b11b8a213617882248ff7166c038802d0a4e06e4246944b0b520e943fd859d0fb21f8c3ee91750eae21849cc81fd27964e1c095819b24f6053a3fdcdef1bd2381c71a83010bde50b20e5c001039632b20e8c4f303a2494a0e5cd83019a072c3fd8d79109a1c2437b85e91ae2176449e84f310ce1e549298c43849201a249ec4c90996124c24a8c2e8ff71fec6b0484d805a149c26584cf127a494c1248d6105e221320e5c1cb1ac124f63c9878f0eaa2184045806b0746164c9c38d708397051401685270996133c0b0826105e235e442687930f1e1d54430808b00d60e8c2c985050a2a16bc0e586bb0c723622426c02d0a4e1334267914503de34cc01b80a9009a387c02f829f1ad60d4c058865b0a7e02346b887510bb231223d1c7550f26336412480f68f030ed408d465da3721576984808a83bb132426587a2801b31243ed4001927a00340ee865d109a166403982ff00020334290944b0f02310c8a2925303de09242ae8de519aa1fec6e34de58a42397c5ce8d7fa37e34861da885d22f6506266ac1b90bde33522aec5990a4215742d588650eaa5074058892899ab148426484cb288a0c82621c00d03ba2134000865d019a148468691bf10ba21948bd87e1283216741da8cfd187351e4681493d801a16a40ee47818992132c3c9878f0eaa1e02494c037242a03da426cdbd0ff7058413080688f471f8c3ee87570f03218404585af0d830514a344001805a341c016802f0cba03340008cfc8cbb19740168d288cbb197471e46638a4e451232ec0370cba4f44066803700e6017c03280b11cb2021c3ab87e30cc63804351c5250b39198ea258e6f28f20ddc71181191d09197603982ff289639bc06682491bb6095c6948daf037200b466c80cf0f161e4c39d8755007a00dc02f80b1010d16e671180a91aa516a60b084c9099651aa000d4791a0634341ae80008b3b0c4c27ec35906ca0d8c7078dd51c9112161a9845888d3150429f846799ce02a46814415a612)) (q (ReplayFast.packedGroup 6 0x11c41d051d38a3614648a98027068610da8c3c38f014e0f228b9c0370a720dbc8b3508d809e0dc49044d318cae4c725c3c5450a8e1c324dbc5371a6109c63208270933742345d0899b07ae2e1a4cbc9b7132d45c609b8486a12b06bc274508da11a0f741e98bf4a11b272c1e789b493731abc4dc508580ae0d2a4e7c18302f6058a4dcc13707fa129c24349b7937226dc1e983df17f126de4dc89b707a2273a7aac5a1074526e61ee83db079e26e2029c05303293d467a889a907a62eca7a8c3dd079e26827a7cf4f07ba0f6c4d54f4f93520f7c5ec43b9812a0f5c1dc4e9f813a16ec1df4e8f85d2472c43d4e3581ee058a050c1ad014206523b2c0c90ec9384e709824b04a24232709cf511ef1376e6ed824d04963dba6edcf4f04a242126e7cdcf212a09447aa4dcf849a092c7c04dab98b607bc6e84d7fa5a209126b5c4cf014606526b0c1a30241355e41a881492b3254c22089589aa727940758ab284a708a41294d4b8b8a14726a4c49f07164c64276817902fa12246a3c6fd22f9350604a83d90b6a0ef269fc6f50dfa1b6269dc7250d2134de0cf814e985706749624097812a025c3a7808696130ed45da48858be208ba3f6c251049e33ba1c0c3592489046626684cb28e630aa021c193030206242ac80430fda0464644800101ca0e040b18559000239e40a687090dee13242678a0d13fe39242f483d5141d0e0638486f7099e156404d8e331d0a17a414dc29b1c9104663f6944d03261c2437b84cf0ab22c2408c8e67013638bc73785e91c8a0a6e1da838082332c240c987ed0ab20a6c0728001191a026c63b811918f90a6e2ac819300861fb4584840f06161bdc26484cd0e0a133c6248be5180a3a6c603871f07aa29842b48c090d3222146868b5d05360a4c5694b098326156469b840f091a1324266818103122c24504816301ca000460284d318f92c2620784c9099a2c242488c049a6f1234a2684c9030206242ac8c830002053407281631a7e3912699c5d9076a103c5f94b09899a132c2078c028fdb010c2ac87ed00022c246444ce5881e4e52656c40f1c89319e12c824298bb092c68b4c3f94c210fc53247ed8fda010c0c987a30a4a00cc18987db22d62c2461f84690ade196c3228dcc987f2c240218e490bb23a12584c04303261e8c194855906fa13242668a57971e11045c947ed8fda51346f747ed8326010c6f9840f0f4613345c78193065215641be46338c0618ca3b2c0310eca073a2fbccad1b8917ce52b8a6507aa299a2ebd4391419010e0218563a71e3392021ccad19ee156463380010056064c1ac852506261f7443087e30eae1f648ba8563019630fc17e8469097e06e46ed8d6103ba166c03891b527964e6c2f985f70b5607f439d812b0296175c2e98093008646ca2b1d44d0ac51eee40e887e8c8b098c8b8451197d630541eb89c2883b156462e841d1aae19146a492130d0e34ea20ec1930f7634f41ac8d4b0a4a0c4c3ef8851083a351c3228d490bde14441288ce68f7719146a4938f083a351c6ab85230bde350c0c982fd08d234cc0de8d530b3650b220ec6450326063c26687050996133c18483ed23a60a2c6a1920f080a145400f83a31a820ed45f28b090c86042c3dd841c8c8b1fb469b86451a7934de2ac8d3718bb000462e4d379a9614943f6819306be133418987df10a234dc6a3840f171d34de26684cb1a6d352e01a8ce69a6f0c248e9944d1a6e4ee46ab47ed9aa615646a58d41032613343f6944d1a8e3a6c2078d430bb2301a3f6c19308761bdc38284cf0ab21a443f68bed076a350a6a5c19308760ca42ac8d4b01360df26a5c55918ba00040728d4b099206040c48c5d02c605346a18d3f89a62832322c03903260d7c21d86f70e0a156432286910fda2e5a41ec1b9107a478443647ed9aae19946a4429b8dee1c142ac824904a2092c14d8e071aae377c6d8827523fe1a44a20429b849609243f6938f1a7a36dc6c982750d0e0a6a3f6c24b049234fc3f68d3d1b6e364c13a8603048600546bf47ed8326092c12486f70e0a156429c87ed1b1a1a64a3386030c66371c36b840f1b9e376c38486f7099213342ac8dc50bd2134c2ec8c268fdb14e4125824903261c2437b84c9099a133c2ac944d1ad6026c3f685e9081e301c5f28c0507aa36746a186031b5618e26b5c539289a064c12582490e121bdc26485591ad6180c31c8e13081e399c72284d30bd239bc2ec8c149c2713242668c051b56352c2698d429b57092413a82bf048135fe026827500be079410e82949ad7039426484cd030206246d38d9f081e058c631814d142a134c6ce4d3f849609246f98dcd1a9236943018275048214e415f86389a6b196c8f74ce5995a36da3f6c527190638bc7228d7f1cdd158e6568dc68abf1fb43c94485899213342424467899a133c2334511a89e18820c9c1931c1e382c0c98d3f1a06149c02685590002388c6b580710b364e1c42e886722ea1e540fe8cd90402092c0f28e3504ea38aa0c9c511289a133c26680a908d251e469e8dd51b5615642af8c4918a60d4c292803306261f6c8b58d430fba218440487d91026384c06581930162354c2ec93870ade0fac27d843f07ed064e26784cd01521c240c98559042a38ac1788e9b0449157e2ac80e51d1d14462af85110dee1c142ac8b9d19ca158c6ea91dd1b55) (q (ReplayFast.packedGroup 6 0x55262969498aa7f1c74a9f82eeaa2b1c2c38494bda68a1012a3dc63f2a3134dea8a8b96968704b42488d36967b51ec5a08b3d168551eea3d83db2979551e2939498a6f314cc9bc554587aa2dd257fc437173d2bde57e8aff07aa2bda59ec3d51679550e867913eaa371c842ee54bb8c5a1a4a93ac62d0d2945b61c583c897f71c842ee9275250111ae34f812d092611aa5d4d2a922da4afa3e3cb8d186a2fec1e88ba88f7b546c5ef46ef8a9a52ea138c6a105b2190411486ef0f7a1f1c138816b0549550625583b0aa7f5004335553da1d64d3231dc63b257d54ee911851c96e71c745b9546586c614949bc5205a40a51924b0c1a303322582a9cd0c50cca4322a9bc1ab09bd54aea958026aa6b038c20449959ea22652a6cc2b929b15296a52918aaa1b1904a8c531da63a54342268b92aa67166c44e53bf8dfa1c0c9df553184524c9a5b9c71116e554be85690d106b24272a96c70b0e121c0c14581952a5651a2400c495100154ae385870901b652d2a94c0d901e509be081826e95a32b44a93c44b088e309aa92c54d06a1548e796824f1f6d54863018242aa3f028c1e4551d8e361c745b84f57849a3d5aa8dc3d5176d546638e94728143028407854758e3a51d258cc63f0c822c62847d08f1fed54562238b8ea85311142268c089853140ca8a4b9f973e30a257dc10502062bea337d4ed0cdd279e0cc89e6a227444c88f94292241545e5a78b4d07aa2d1aa8ac5050b9d544e2d0839ea48b49144b6551181be0aa411f550f8a361022a86d31d182d53ae08a94eb0515542e00f80f28c7718ec9ba482190421f4aa84c04b022d541e1e88ac2aa0b1c0c08a9505269a0c1490081c103860a2aa82c5c70b961c0c18494eb240207041455413a8260df2a81c5450b15042e04e83cf021554060d483d709bd53fe28785150b9d04860cc82ef0f9e1f4c3b7877d024153f60bd8434a9f726743e54111850e0a1408891baa9f31bf4381823d291f523c14554f788ae4d82924d24909b5523e0c182b0909f07040e182848243523c090482b9056213aa7ac5450b114c9e9b5812b264d53ce2a285869a9717246a554f1895a49ca0e5c1a301d6072aa77c4350862044c1a654ed86120c1421854eb83860c24306851c9f67093c7d9466fa2a610da335c66f0db619aaa74c61914d5481637092049c6b10dc71a8430a20f448c8768359220d539e5be844d17b54efe245818308714bee08193be8c870274085c10b0c851dfe34f812d0d8e1dfc0a752318c32288a3bcd2310ef1200697d93748c870cac3218800a9cb1c5495754e3a18a42a41ac9098a9c306644495271a4e204729ebd3d70cd1537e22884eea9bb045414552eb83664baaa6ac0eb2552125442188410ede471c08f816b1a6d49162689244a99f283c0758ad89e471bd438194ce9b9f373c79194d52005384e7098fef1e4a093c7d854db856653661238268a9af013c1e454d5849e09447da42c58e3e532215bc2b7058a0912a69c179090d200640083bc97572eac5d3844d186953460d68d6aa99f115c34841cd839a0492a66c4952441532e2288d309c6b043c2044135803e04d471a54c982064abaa63c10304e1531631f841ea9871c7c26f4f239b9e3caa6edcddb1e455286a50876aa9831ee413954bf8882301aa5ec3d116ad52ee19d85cea9731c5c7f154b7834603ac97b8122a96b037c0ca54b38e3e0f6ca2854b1889252be3918fe28d7b1af43c454ad828204e42044889824a222433454ab822a0a22a54c24d1dc1529e01a81ce83bf077c3c5535d88924d72a52c17b086d528e0bd918aa9431edc139549f9e66093479f508f9ef6092c847549d81be51a2a4dc82b0f99526601694952795525e0168089292b1d4c8a2545f8d1e517aa49c68f0b1d5246075811c82cb00c48a2412782060472091c12702ca048aa47c16b029d30b612893808eef1c543bb4ad1986a1104616498395a2260c1eb8ae2a91b1c747f152a3891a0ec251cca3507aa28e27f1c1a325453ebe1278f1c9e473f8c791824f1f5d522e875828aa913012c21c5487894a1b62a42c1410561520e02c91baa8f72d641e78b70a88b0154a225475834651ce17794010cd951c65b19221182951a61548244975711242258baaa563040c95854658e221864334546380260064032545f8d0e14eaa16c1a308920f3ca16545d809a012c14551658c324592a29c24f1f0d514622492aea88b09ec0f54fdd86ae3f72a1fc447252550ee0d5942c86731f643f28338a86b068ca1a524ba496137aa1cc32b083d50d6225942ca85f035c121542d8e464b26964913e82a703ac0cc8152811b19043364089811a000c0445207a40e4682a0bc373009e50d2a06c0db04854f9e027834ca7a34c1418953c58192221296cc1a525b12276295889ca3a7193c8e953bf88924d2a747c1a71d1d46fe29691bea77700b4a104443888650ea9c3c521270d4ee61338068a6b3067c9ac538b83424b7a44acb8b11294dde0169144870314941c0534f84ca4dea9a3c02f237100162908004a68714848df533d85ba4eea99cc49126714c762259342a53f06a494f531983420ba292ac53324a94c5e3279376a583129c99e52b7833a0bb2954c19f258147ce17d91f290db06f4436527b814646b26a6c41d1a99495601a8312a48b29241eb8a4ea47b01c42cd81fca3c3) (ReplayFast.packedGroup 6 0x46e42998d2c87d30fa405892c6a75b0354670835300723a8c9bf91671d3a140c1ae83670bb23894744804f1aaa10847388e3f22de361a71fc4c7098220341f480b100c5361e26184c501960fd206ad6111c0a0354626d37f1d39035606a8e3f098e130c751859907062fbe8bd885d26850356b088e05007603541d28ea3064e56fc9d6851f2c2a3a7442f85d90e7e361a06ad6111c0a00ec26180d52b7e0ddc5de84c1189a2efa06ac4c709822fbc1c580d517d12ffe18183172a75035675196111c0a00ec62683751d3a1764626843b01ca1ba4263816902e61b7c06a92bd250e1cbc9eb8bfe81ab54a407980d5090e1bc437e85e917d53136273909509d21bc4a9494d297df5844702803b09861314b0d8bef09ce425427486f32a5205ec21a8c0297df586cb088e051d4600ec26384c3098a0dd474e85d9189a2fbc5fb845125d2542cae74c4d9d46584470283751d3a1764b0d84c3098a0e3c62696171845313675196111c0a0dd474e85d900760c0c62684bf08a2459c285961d07860d1c013806101864602b0ec4c31c4a581c1ae8ba2ac37130c2608c0cac331ccc2734b7596fe2dd45be96178e664672b0ac3532c22381426384c110120f8c2ec89b71d395846b0880371a5a131c26092550fb21f6c3f2880907ca02c402f9613898e131401e804f066a3892b08c36106aa3a248468e24845f17ec11743898b320e223d4c09d0f512b3e1f083d9159d26564ca8b7d07ae2dd2b07c6270c56352ab06c2e30c9a1c329a4c3e12691582e0d0889280b30164b0556078e661704276817d07993d36b038251049a3d32b05c555069958263298436ac0f3c841278facac0b4b4412053838a624e0ab01c6090c0a1c32b00c64f0e1a182421c55ff978a2b1430c8bc2abfb202c3ee55fb8bfe17f438655f984c61a148f755f78b0a17a2931c1a707a602f26e6c09d24c537266e68dc9032957d62dd81d510f54b2639081ab07b64b22af9c6490c8e14729c5c1a725ee4e2aaf8c63f088e19b2af7c64b2bdb0cec8cc95eb83160f32af4c1a724de02f2a62c105088e5312af3c1a1024949b69369280abcb1b6c17755e38afa578a353c6ab0d4e1bec22a8d3b0c5638d41a086a889bf1c7c26f55e38b061aa2af0c7250db1577e19d93369f5f1b9c2f044df83520f8426f4ebb9d4e093c75d4f9b9f5e3e6aaeec6271a7539ee62d8d1303de39ea83cd07921aa09347e155db8856015c1a755d98c9610daaebc72f08ae139aaeac5b701264b6a138cabd17322e0c5458b9716462be426385bb04e15706ae08a40aba7154438655d1970e161aae7c3ad074614148b383b0a9d353a453455cd8ace289aae5c1c10429572600b801d00c54b0e961828aab8f12b484a55c5834e0bba3d4c5bb07761ea410547ab898e0b742dd87ab0415570e0318049009e0f32ae0ca690ace299aadfc03b22d1515638b9455267d56f62d1839aab7716d41e885e0ab731bf437885e8ab6f15ec2c086a8a9170454698919b2906522a2bfc57f0af21aa2adac29f050d4b3e96783bb0f53200c3d4404380860332ad9c72f231556c62a483730b1526ce38f89b2a7bb15149ee45df8ad6177aaa5d09906ca4312a71d4e32a9642841aa90aeaafb14ccabe4b738e362dca4b0c1a112c1547638c951ca9ef14b49bb54c38e5e53daa55c6572955520e2aa9482a62f043c98b52c18d664b0204bc06d012d0cbe17e832e8f83032c3e053cf84ce4f3a96dc3df25b503fe08180fea913013ca445269a4d2530aad7d0c5203e07bc7df55ada3460c32619cc33062556ae01681ef039156a681481ef1f95256600a801b00c913562fc84d4929f25642258447129d56760f994eb8f321f3a884d4eb2335437e88490df06be43ba884c36506ae44228a0d59d22820f3c5da55a7802e007403250359fce40d40f79122ab4b0d5c1b283612211568e7f390351e0a418c891852703de5262ad0c5450b9d52fea5f8c14ab3f2d844f2849116bd56768a08bd8ab370494accd26d05d1565e2a683c127cd55e60269578ab2b01ec23f81428b3b16743ec47438a661d0aac9c56929c156461cc84b4a74f00d49d34f6ba20607bc8184f379e423cdc0f78f6aa0573f3c81581ef21dd563e7678ebf03de3bf291dc52f006648ec3125563aac629022a7c54f03cd2bbe0828aeeab1b11045a5558b94d2112c5325587ab0e2942ac4c5990b36413aac3ca4f07aa2922ac2ca3f148a0f5452355838ada15ac60d44438346110aaa2d54516fd4f0e03b93c2a3b301148ec5581929224ec1ea8944aaff2f045df83d517594a9e46a844111b1318663092a724a955f62958525200155ee293852d0a664402abcc54f237555de2a7820f237555d60f792ccaae754a4134500da78a4032ab8cb6107aa2d52ab7c5ef0c4555b63f98386aad72e545c183d5172555a62b4953e927324d41ed8938aacf0a7412a94dcaacb29441e88a48aac711242268a70aac318b469d555f8ada15ac5ef555d9f4217647d2555b8bb23b02aacc5210a5643e2aabc52d0a423fdaa95c1c32a55555601991a6aa6b1834a9a41c980e20722aa9c53329314b5e2cd807125ae021aa14c52b220934dea148d3693cf068c4f352698e3e49a2aa8cb4f169a0f6c59d52778e4249dc941554f8a8a470aaa6c49117792c96096812b1649552ea71836306ba425a4f3c1a513cd))))) (q (q (q (ReplayFast.packedGroup 6 0xcd40a2851f098e130c260831707c620d44068837104e204441dc4991d21204626184c1063620446454827898613046938d1910231b0c24d43358a6e131c26083351a4e315c2ec83e3100e20343f2917b104e20dc3ce83851a0234144088619074a34b468c4811898a13041b6942b1a29186626384c116e90cd629b851f0a060cd401c8c970bb2131c26184c10bba45a41f188070fca45ec3ce838318e231d49f3959707162e845d187330bd117761b7837718e2321c2d7c53f0f3a19943f2893c866b147c18d84c709820cd43c587930fca203c3ce83e51c4202c424bc03906de4b1a19ac51f0636147c8e0824904a2093466e83351b590c6e26384c10bb20f8c4088809101e1e5442f885b24a616ac27984f70c3215ba004c0a10a6e035464885dd0a6e00247468d1f10763a6424b831b16ed125e6ab8e690d86130c26084f90f2620e424b44f9a4a6508c124915919ad002629b8d1f10763a640049253284609241268cd71b520cd601d915c801314dc68f802d1d32147c3c5878f275e1f9440988611c6e00e48b485371d32147c26384c3098a0dbc70e8333066a13dc27c80090b5e0fec35d939f1cd120ee0168e99098e13140a2883b1d1a31343c587930fca1d540458007066a00e470e836f22d13136a11816119ad20ee0a2802d09861304361849b10761d5c9cd8d7c8bbb14dc68f8c91005a3a6428f84c7098613142608317063a17740a288351d1a1b0c24d883310761f943ab808b0112001c0588335258e387241ac4c30982129c2568ba08bbb32440168e990bba0e9471b93af24a6508c124806919ad17766488e99098e130c74683ad1aae39a42ee89e9071627b22eec14d2a52335a050c5dd1bfe20d406a8c6b0142131c2608cfb189a32e4a1182510f26203c1f283e3016217446b291e3040208941788db4989b33ec0508c4d0162058490b4c4d805a131c26083e510221d5c6264cf58026017a41ac5dd01aa130c2608df51c0a37e46ff8cfb0d8631ac41a886510ce20e43ca849b24a6508c0a2824900d232e241acdff01421b0c28f84c7098216bc27b883519ea0f9241ac4c7098a02c403383731bc20ccc69688350fd138162ee80d51bea02846ff8ded898e13042ec83e319eb203441b8d2c99d71f643ed87e510121e746578e6d1c423a0c2108403074f131c2628cab074e0e2c5f24caf898e13042ec83e2995713145dd4825898a1304332830d104a113a1c2c4c709860e12650c3831d31177606a80a11bda141c28f84c7098a177401e804f061a1f643ef87e522f6204c41b833507060fcc6968e111c1238649e08ca08bbb37b42ee8cab0fb20c44014805e9957204c1f985dd245232866f685dd098e13046558ca123421f6c40483e318ae17448ba8ceb247a080411282f119e932ae6f6850724aa1f8c3ca8e05195632ba702d423199532be92a87e30f2a508c6284caba4a6508c124824d195e038c12282a1236a32aa6f6c5dd1a4e49543ec87e30f2a1f946f69229284633726f6c4c7098a00f402783351c411776058851f0bb91cf6189925b07e7130c26285ef07e5177626384c107ca0366afe830c8143147c28184c3098a0d4c05080d906c60d841aa8e7d1c3a35542108e690bde0fcc8b787df237200bc64840d986a602846fc835d1bc20d9c6f885031aaa10846f6851f18d633ec01685ef098613141f9881b10261e5443980d9211a32e206cc2511cfe1cf2050c0d91bfe33ec1a9851f0bba37841ad8df101421e4c3c7875510c231ac0168c4d07be364639f8d64814337fc67d8c410a0e12fc635942324a632e4124824d006e48246c88959231e012ca4e80a09aaf130c26285ef1a5a355c1f94d2d8986130469645dd81b233ec2ee8ded1c0a32e49da8d869c0b0d4c98145dd81b20d4c02785dd19c3482465c45dd81b233eca1180d919f600c412883530bba37c43c9878f0eaa21846358ce1089a4e0a670c0d91bfe147c27d85ab07be31369e58d648bbb141c2818e0481b30d4c28f836106aa31346708e151a2a505c01a85dd1cc246e428195db009e311c2858509098612fc26087d90fc645ec3ca83831c620f0ca118cd1006e0364013807b071e0e640ca8bd103620182702c421069e006c90545dd898613142ee4ce1898613146708d01006a381470885dd8bde177418a4e05a70232f61248251272632f2696c6c3092d33862818d550842338468780350a063554210804f062a1f8c3ca94232412332a670c51f098613142f783f322de1f7c8dc91f3006a315a626c51f0a06130c2628e211a4e3a0c6aa8035084239b42f791b90bbb496c1f94383898e130c2cc838281ab03547028c4d1ce2177440387e52c26035470280390f3a389464ec36f00c91e7626384c52745177606a8e051ce2131c26083e50162177474e837900cd177673884c1098e4f5a06ace7101aa338426384c509824eb4a698e890fae1f643f187df0fb61f943ca88271012113c1f185dd1d463a722eec6eb0dd21b7c262855906e6199c712888b110e1a6c3ce8869193a34b42ee81f329ed534e73894d3275a39c426384c10fb620241f18ea306f63a72a69d2551a594f5e1f18ea38bb23a8a9d6ce7101aa338426384c10fae1f6c40483e50162019a1c2c073070939c606a8ce106a64eb4702803306c60d841aa8e9d1d1238942a48d55084239c46c3916f0fbe) (ReplayFast.packedGroup 6 0xfa408f8425078a0e6c1d0801300f20e9c1918df9188213fc1e6816f09c62f4227fc4c3097e130437a86fd0b8257442298bd0874f130c26083a6878b047c05083a51bf20dec1d2811f014237e41f48009098e130c26084ff0af22fd46178ba107be272c05183c48af302846fc84530b1d13fe08f80a1074a37e41f4831b001215e427f854928c6019c93d83a28af302846fc80090eda15e4230476d8b1a1a3c6da4425823e0fa418d83070142002426184bf098206140c3807b07420e8c1d28df906f60f142e083cd084a0d1427f895702b2209a27fc4530b190f16ad895030799047e1f4831b014200242618823078a061403d83a310b611442298b9106aa047c1e6876d1c39047e1f4885b08a2114c18d8823078a01ec1d083a3001210841a2811f0b1a13fa42dc3e92c3520e6374816902e61b7c8c84827896e477c23048258e060f0421c482387d2130c26084e318190f161f484c709862f9c4118421078a064438583cc878b0fa44118423098612fc26081951ad60f140558c0d097e1144270960308120054030482387d2130c5de882307d2047a3b6c5c129e505be21383c30329047e072848d0876130c0b7816902e6130460684ad1416047c3b691c7029d208e06a852f10460fcc8b787df234246e40178c5090470fa427f800909861304606845108a62e441aa925f1c21204626384c317cd13fe05080d51cd2335c1f9916f0fbe46821f4c31b01420354238847708f213fc41183e90732209c22884e309c2114c25188251cd20fcc8b787df107202846258307001212fc408803722a606541e183c508725804a134825860e002442d803710221cf48a980f30872035c2a4882490b70c1c00480d5097e216c8d08b7712561f641aa873d10260fcc6228e1107821c3242dc4bf1876574449585c10e7a1c3241cd1a119ad209e41185ae87d30fa4411c4c70982208a412c60f0a3913fe26384c109fe208e24f838b17d1204600b802501e5202e49c892689ff13fc2d7473d8a8e193c28e45af89822efa27fc4770142002425f845109c2114c18f8df918822e1c2c6431b86360e441cb83e9898e2eb218dc31b01b10e9e2288bd08637131c261838d17cd03662618bbc81430e9c06a80a101b231ac1d380d50142036429183e9063633ea1f4c3a709fe035405080d907d233ea2b0c21929050fa606c804f06a633842b083530bb2131c26094230f26203c1f4456181b2176429180371972508c3c788611b210e9e1d384ff89fe035405080d9001215841ae85ae8ac313fc06a80a101b200242b085afa71a37822b0c0a10bb2131c260881089ff035405080d90bb2002426384c109fe15845d1873d0b5e20446f08e0900720c9a39ec5611bd916be2918e770b5e38622b0c35d06ce385227fc0d50142176429184c7098215841b3866507c62024407885f10b613fc2b7456181aa028406c8df1074f00249d840d98a460d8c06c8cae8143035405085610a4637fc1b188251d061314260830d0fb21f94409873d07e6388473684210ff20e9c24f8c048ff3130c2628c028e7b0d743ce45dd906e12622b0c5611d0600249c6456186ce002406a85dd10461f943ce93b11c41142639784e689f300e48bc444f90161fa2050c4f90142002406a84c5098214247418665089e208c3f2879d1c420dbc18f450986ee0c7a27cc0a101aa148c26184c51bfe325c017882509361cf41898e831c7639b43ec84f90fca3a443ce84711c4210845e344f98a462094261848d061a32ac67583fd1779126e01783850fe60c4a1c1d5fd06250cd61b8935683fb1ca49b041d180e207f2050c00906a60d8c18f8dfe8013035405085370012074474c835d1c42013c01c856083a307441a992f883a314dc0e88d1f0a3e0c7419a83a519223a346ab8e6907061e4c41c8d2c8707508c9298cd704924e4219ace3707061ff43fc917b0f2a45bc42e83f31cd20cd49ef8e8c866b324462684f883a30d4c28f835d06ce074419a849b1a0a38247189415211a330224dc3830ff245bc1f943358a06126c19a8509070645ec42e91be8a1338c49ab8e08866b38b45f7838283a30d9c1ae8353066a4be4281849b0a0e0c741d281d08937340468a93571a1d07462ec81d127ce0e2c41385f11aaa142424d8e612a6a368a0e8cc711c3238443618cbd03a1209e2ec804f1aaa142424d8e61243638fc668885104a2223224dc6c3009e176426184c1084232042798e3f10ce20dc3ca849b2846494c0a28c431995142673284211ced0cd62ec835d06a6142c2848503098613142f780391aae0cd41d28e19009e4f9c71f838f22de209c013433586a645a2004c0a101aa0cd40044ba3898e13041c183e316eb20243fa493d8e5a17a241dc72d0c961a4241ac5c12b85209e06283fa90231e743f4880b07c520360278c9c900f006c079461986ee019a2eec4c5098250aa19ac5070a3e0cd42ee85d91a4e186426184c1100e20d45be84a316f5201e64b81451d22201c26184c10f2620e424c4807805a47046ec824904a2093466e8dad01ae090c13a8d831aa118662ee85d9192e349c19a81450a3e130c260836f1c421e743f787eb0f2a20dc406883a8bbb147c26384c10c320f8c40387e50f3a17741b78e208bbb131c26083e3100e1f943ce85dd06360dbc680480da38209440b08cdc8c33203429b8618901b)) (q (ReplayFast.packedGroup 6 0x2224608416f898613140b78c0297a305fc2764bc79762192c21a8409002a20d25d8c64b08aa466227cc4f906f92e8e30885390a6a0df45cdc43b1111282e29a85e8926b0bbc40ad4010ccd10a637d842907850d160518191031612fc3868815060a0d1419d8009098224d421285350bd224e67a78b7c902b10e423e83c6863f14e418f458d8a6a18c2191c5c9068a0f3206cc0090c02180c2f584c3098a38dc6d48e69019e0fec40a87f7194101e603c8df106ce37e2050d5fb0c0217f40c6843480f30d8c1b08e7c801324e405080790b1a462c0bf817d02f60364273849f0646002425f892f1256249c4e487031a960ff421a49c9884a1c348be864f072e147249cc0a101b201e42c689a709cd163619180a101b201e400484c70de61bc4a76858d12722724274817902f61224243922307fa24ec28e83911759272606c80a10b1a269e26389a692730364050858d098e24e44d3c49f175924e603c80a10b1a1ccc26384e903622e0c5f583df1361163619180a101b201e40048d4912620c7c03c83230b1a24c637a86f32bd91636004807901b20c8c37994ed124e0284399872f0b0e1632493c50f0a260d141e0458d814203646a4893116ed0c8e26384c517ca0364050816f9a9232aa050c4ff01421314260816f0b1a13fc03c84c509820c8a2c6c4ff01b201e400484c509820c242c684ff01421314260816e8b1b30141fe894507810c8e4138c0482df0cec602413b8276009a050c4ff01b201e400484c101420c240b783fd0646249c6a583c1068a109428e83970b490f066a583c7079a0e5c0c596090a390c8e05080d902de0ff4184807900120c8c1e0831f22ce0e2c00b8d4b078d0f061e08df106aa38521e0c35b06c23782191c0a101b205bc1fe8309001213041a2832307160e5c49a851c86470024192816f068a028421480d906120024498858d06c20c8c8be80a30b16310425f83c08b1b24c40b78345014210a406c830900f2002425f8c47064645f4051858b07831634396870d2b921092191c5c12a0505be06c84c509822e6c0b7838b07820c8c498842f8a9235521e0c4c5098224e2191c0090649028626284c10142301206ac1830316351c24540a181b201e441380a10e061bf41e0936d0869028603c8827068a0c1406c800909820c8c0c5917d0716028449a842481430364191818b22fa0e640878079104e0d1c18280a1001203542178e6907e645bc3ef89c90142035426089311bf2249c29783130052009a217c079104e0c8c21780d9031645f41c583452336269a4e4c38b063d269e25f818d0e1a00244d3872d0b15269e050800902d213042c38735169a539c583950d17b50c8e03c8827068a0c1406c8009098210d437d864f078645f41cb838b0a3a005c1918927126201e44138345001210d4325858c878706141e1848a904f10cc218818b0e060f3206cd61b01b21fe218dd5b30c9653f206cc31b01b201e4413843502f6462c39986f52b6613a40c584310012130c408833b068a45f42c38b91074a24c218dc079098e130c3798703231605f418d917d17cd0c6e03c88270de6462c0bd8433060a139c90c86530c9e0c6c00484c3102212ec4a089c8863701e441380090e52139c8c584ab02f60c6c4d384350c96194c408833b063e2dec2c68930904f1fe403c961b104e131c26189a706762f9a4d3c4c70986269c0bd817d086e1c0c1e68be6934f462c37986f5086e57ac408493180f202845e84827ac36282c03c84c3178e2fbc5d19219104e12ec273482789862f1c03c961b14162fbc4d38ba3231605fc0048827098e130c5d848278612130c25f85c12c060f342018429068a24c44134b7b89862e424d3cb7b134e0f7c5e94bef897e4d840d886f50df21ca42749345102212ec202840907960f3428a842b229206525e3d61b141601e40508009098612fc5e3936126de06c437a86f90e5e13a49a28b91102210241e5850f074a161c5e8ce7d06c237e25e3d61b00f22f1c8c5817f1416002426184bf172220444df83df17a217046074bd18612580c1e6917d080610241a2838d004a14725e3d61b09862e8e399876d8eda2e42505c079098605f48c5873317222044051876c93930e3428e4957878e0f243818947831610e249cc3c72a3e17044e483df184d22361e383c90dfa4c421e2d3af24a503ee04680fb298d01e60048079078a223449c84c1177e0c941d54939898e130c2608be9128a30344a3833b10464efc1fe8d4a911b0f1443ac4c5098230121e2c4c7098a0f1443a8be51a922eea43ac3c50ff1216e8e3927e904f1aa43864823878e45f42108345030a109424546afa77e0f1a1e2c3c508a610ec05084c30d5e127c41c8c108edb26fc1ef8c0e8d5f114c21d88228af3268c1ef8bc0884b1abc359851c878b114c05084c710ea10941e28bed1a922f0a03cc43b00f215e43b684531047028441c8bc28edb130403c8bbe8af332ac03cc07907160e9c1e28079071613fc263845317d913fe26384c117d10f1621d80a1107101e603c80a1078a586c43a842588761ba426181690dbe3044a398b5e87d3028c1e643c58ff2130c26084531819047e01d916680f3130c2628079023e300c26384c50982127c1c58bf0874f131c2628be48637130c2628bc682df13142608bc8823f32ac03cc0a10012130c25f84c10636) (q (ReplayFast.packedGroup 6 0x37dc299835306261f8c3ab81070fba21841cb8d78874f006467a43978162393426484cf1d260ec439f91cd07b22eca068cc8d005a00f46fb80d10162323474991f30fc61d5c083d3cb1af103466fb84c9099e393420e83b11329022e430873e807b32340168429074e26dc1d68c8d005a10a41d383790072133ca0b8e1b05fa06e426484cb06fe35e47498e4d00e214b42cd84a324a613f42e8873f10ba21948ba875503fe021c04580b102562664031899b007a1a9439d846d072e08ac08383f101a220b227ecc8d005a10a41d3853706f2133c265858b0a1a518c1d144a380e2132426787930f1e1d5443080870e7e02c42e889968853323474994f70f1e21846bc859b0a5a132426785ab293239341ec83e114b510762678e4d09fa0d5406694171c350f0eab69254878314c48fd956e872f032c0648396874f03340f78043083a3a541d383c104a24e0c2b6866518c239e48ff8df68783000464643a78be217bc1cbcda728ce399a184c5ef07f1077e0ef914482e706bc277413b89be433c94040a18c9610c203cc2e50b961c32004c0a1001204ec2298079098e2fb45cc8008827701e41d3400981420024184839702e603b609d853909d2139c0bc872f194a03b21cbc07910210c2603c84c709862f9c03c84c706120ec45d64309814205ce03c89a682df128c84a413b8e52128427340ed890e1bc427340d5827e04ea050c4ff00f303b403c883901420c24498816f01aa13040b9838b16f905ce0768079107205bc050830912621304004853907562df203cc0ed01421bcc18494ed126205bc06a80790dea130449383c102e6202c28e839722fa028c49c4173814201e40b98008878303b40508309126205bc06a80790dea0024260838b22fa05cc0518b93182a0f7c4e0430982de21d20b9c72d0e4e18c2076c16f01aa028437a86f1001219fc0b9838b078e03b4210845a82e70284260816f001219fc5ed843b11110366230845b067603620b7c0d5014205bc21d8d490e5e2fba0b7c0d51a92028439b87290e6613140b7817317962d2c5e780090c221b940b486df07821b1403a417382de03546a480a10e5e13145e6416f801201e405087290e5e035431888391a9224c45bb40d581aa196c03c80a10012184437484c302d205cc36f84c5098205bc610830917420cec498843b0cd22e8c44586310faa0bbc3958b6e86130354184888b0faa05bc261816909820f0c03a8b6e8787028426184c10e6a30bc1ef821f13950c2600486110dd21b7c33483670ccd05be06a84c501421ccc261816f18461cdc5b483c100120c2429a8e990ad229b20b7c0d500121844374816902e61b7c5cd80a1098624c40b78b908783002430886e902d21b7c2ec89348613028439480d50cb601e4318800882df028439480d50cb601e40b7800881ab028406a84c3098a1304610872f1849035606a80a10df21bd43788009098612fc2608c310cfe57bc8cb86811742374c1b38dca81ab01e4050800909861cbc39480d512622e940b7c8390c6103be0d884e881ab028439784c30e5201e400484e10c6214e41d88bd480f30284004861101aa03bc397873700f210ec61d86e9098605a436f84c516d24ffc612407981aa1fe405080ef0e661cbc06a80090c02141c28786f50de6036419d84350b0e05ec0c584e922fa2dec03c83a5063d03beb0d80d581de028437886f500121804076838b01aa121c0c18185079a1bcc26284c1179210d419d867f08c103be05086f10dea002430080ed0716035424381790e5e1db427440d58142002437886f50c0203b41c580d481db0f1c1e1917c81ab32ac05080090c02146c28c85070a1e1bd437886f301b20cec1e1917d07320e2c18f80d5086a454c076872f0e66161c03c8b7681db002418f86d10df21bd437884bf098212f4076919700f22df2076c1450052180430185eb098a18d498e824901de368c7308cd101920fdc3b180ec81ab19fc27080d481b3251c1e640d586761182050c009098202840b783090a0e17fc30085fd0782255c19d961b01aa0f0c21a917d0b822e4c60a93dd01b215ac53243c18142130c26085af18190d160758ad6861305bc05084c1137e0c241e089450852352c4118397071614743298345064510a626080a1137e10a41c58bbe8853002429c84c107562efa1e0c16f0142002426083c10a7214d441c92ef17250f060b789bf0612028425f84c1128a0f02184c309060e0c1435743c19a96249c1e084250a3a0e5c8be819108521c324dfc0a12c3520e600485390a6a01e22d7c38b014216ba0b7c875014305bc41c80a08edb10ec5f740a1a31605ec0be87750142130c5c88d4916ed02868c5817d064605fc4df8009097e0d4c1ef80a11a920c7c497892b178201e42e08535139102865e989bf23160d4c0bd80b10012130c25f876d177a170425580a114162f1c31849bf898620e49b089be91030cec4134839898610ec228845311022e44608883914c530ee261845318222e6621d8c3a9103114c228843b17a6123400486110dd21b9436f84a118862e5c5cc86691102214c3634c4388a6352421d8bc3149620e62b6883898770024444c6110dd205a40b986df111126fe4df8d4913452f4e0b784e708a610ec00486110dd2130c0b481730dbe2f4c6a48bef80121844374816902e61b7c4448bc297a7) (ReplayFast.packedGroup 6 0x530c02f4ba18b8254925cdc19f092213725ccc0230b1243425bdc72f08a64d82435c7c910d52dbe32b94dc8edb1db47ed4b6988e254d2536c33b07d128a635a82b08f8708a499087c3263509b613680a89417080491e49c98b4611dc1d049bfac0610224d3c4772b79266e300899988e210224a3c095098e1f3c3e9876f0eba05dc49cc11d028e02d249ad53d235d237e28285150c711c066428d7500e2344c380802d2752344c7408939031a06440bf818705c60b7c46f94f71d0e39eca048dc88e033214380894712720b7c170814505aa1be436c8e75031a06440bf8187029a24d466748df91be494a4a3c145190a24e416f82e105aa1b5c7438e810a521aec6898d7511be166c94648df92720b8417188de927305fc0c3818d032224e41308dc8927332146898ccf0062092417282df1d02494c29687930f1e1d544308d7500e21cfc9708086926b4d3c6e449278a2a102246fc251049a333c98f8da0919b010cafd48b7899a4b4a445d2d1048d059e1548246817f0dbc9cb40b98172059c05f48898e321f3c3e8888310d23ebc336487f85b6040c3b048398e2e04b424992e4905b069c04a92671a81208e3288289051608e414f42a7a50604ac153480b88ae475a402c5030a1e18e23fcc1d5012616dc43d87d5a54a02f2374c2910c9a1a62201c47308050f1629683c48dcb48c451446afaa6a4d322e5c37725f116be31f899d10fe57c220ac56903e50f2e09181a325ed0a5e32b845c845f033c11741db8e0655e41444085a6120212044c16f212a12b40d7918b0de6076c1e586f923ae56cc25784c90112105408a82cd052e18d4aff8ef4882b53b421a8437009e16bc070950f0265022684a8089035e56cc10c816f095a462c37981db07961b948eb81450d5e1ba401785cb1f3a20147e44089a12a12bc0d795b3082a092431a816f095a462c37981db07961b9437c84c90ff21f540ac91e701620514032835301124c2492a47f981824bd23eac2490eda54d421a919b021e1ec615e823e8edb3d34841824b1ed917fe1b185fe8ea314cc29390a0882b1054016816f212a12b40d7918b0de6076c1e586e526de56cc25780b1028a1d448d487930eaa02223a8c51f0a6655ec3a891048ec714ac292852f2279105620a851f043205bc84a84ad035e462c37981db07961b949b795b3095e051435786e90a5614bcabe90050ea318c42878588882b1054001821902de425425681af23161bcc0ed83cb0dca56cc05881450d5e1ba40a280890eae1f8c8dc4415843205bc84a84ad035e462c37981db07961b94ad9814508291d1eaaf8a530ace294220ad36f01621abc374841506a60d941b0858f1fd51ba69b780b109a23f647e780890e9e1d443f288090dd21d1c1a983670b1e3f5a3a3c3eb07ca17641d994171fad1ba620684371c6a34c47e681130a1e07b41ad869b1f151b9697c917906de141c71a46af816213447f38ff901121d443ab88090fc61abc1f585d91fee26dc7e986c5805e0c42357d36f06a64be47e983630b1e3fda20ac02f082a020a352c02d23521d4c04145ff882a02221e5c3cb06a64254256816f0162051426885ff06e60dbc35286af224a44dc87d85251e2600bc18987e30fb61d5c404808507ca01ac03983b3073a446a357c3cb0bfe1a941b7837306a602c426895590d5e430484e90d11dda17641c1c02f07060faa357d1d7035e56cc2e546a5835e425425695b30cd117fe0d79095095a56cc33481af23164254256816f2b664dbc1e584af23ae076c35285ff0b96008a2ffc6f507d21abc1cd83530162051427c91790b12143c31894290bfe0a7c12486c51d864e9c77d46c5a85202243ab87550fc61e4c929830d1fa51abe282864309f11a962e590d2878b00b41e246699776111c5e146438a1a14142c445ff9dda3f0c86990c1213a42b485b80730b320ed41e145fd8a26142c2c445af818206521e5c1af2b6634dc84a84ad035e4dbcad992f9028a163c5e183cb1782159c5bb43cb9e2243e489b906f04e300bc40241db8432076a136d19b2299076e0d7805d002a004c8c586f50de6425425691d702de09b413883cb074214540ed4271835e12bcad9816f26de475c84a84ad23161c3c37986f500ba00e401b826d04e200549f3850f03b710240ed843484e3163c2188e351a620fa4a9a8601053a09a4a7182bd04e109b69b781af2b660174009801123161bd484a84ad23ae05bc69b826d0b5e172e166829e8b5f00e402e858f2a5e2dda136c34b069e0f2c28683a083ff34c4a4194aa83b705ec07e95b316ee2f0c5a4844d2919052e171810d296a1934143404785be316c62081bb19f2172c12482cd059e358c6348dfd27b600b42cd925323c61e2c3c9820522ea1eb40ff85fd1c06011c6d98261196e0324442826d03b607543a388b7119a237c0a582e90d7e53ea023c5fd1c0633e463485cb049237f4929878b0a5a358c2cd802d18b606ec17082e31b1e35142d78deb060217bc02345fd8b96098c6d945cba6f636ca2d7c0c505c20b8c6a2823f04b637ac0658cb68b0f14b49f594f68a3315042b844ff8d0649e227ec0c9110a4fec3d844a388961f3c3b78105269511b62dd8642885327cc5e28495177d00f601e8d1a883b4b549cd4397837a01c439d410783764762068c3b5147d022e04587dc807b323401680d1007a)))) (q (q (ReplayFast.packedGroup 6 0x130489f8723092a16dc3e588f924fa267447d863d014623fa07fc8e30402041c161822505720b34167824903aa03fc088ca6d11f903fe716800911c6075416e81c30222229447b8907117623d4481890525061c840ce812b0b6e15a483d8ef120aa3f1c3e58071040600b44ce874b0bea03fa088c8e30402070c0e0851316de0a0c08880fd0c7a1bcc0fc8e8d1c7e52342b4891c9d1b3a4448f4e3fa8ea248445e891d0e260664a3a8893123529b60e181c1051e33ea3ddc3631861041e70287bb020e0bc414f94c32b4d1eee08382f10f76246249dc5c11c7d242e220943a8f771eec08382f1053e2fbc48580fd1d21242e3dd81c103862dbc453c945088224fa3ddce39020f041c377c8e303aa23f2051c0a30a16144c9fb822311c60804012851708aa29b4377893108620f2434a837913360ec2083c8e303ae08040e1801d0382144c00b8b6f19f60a0c0888e8d01fa1bcc7028223043e17f4032835303f2242c74888e9114e247c48d8107123907e621d93611275041e2b4871920aa41ec7788fc70f7607e403881069d1b238c10081c30382144c7464e918346566a488c9552972246a485c90f12120414a468fe312161c8c48848fb920223ec1ea89029d1b0a0c08881830df60ac247fc90111fe11049104e779cee0eaa119c5fb04653a26017830e9d0f1614325845527d93a0e80481ef20a93a0676681ef1de134160c38d0497df070c0e08bee9003067c4004cf98a5633e2416c3d91059233662d88cc827706ac09d49959ea2265273fc09524c510f622a95ee821710f4085423b827208ea73ec267249939ee391953688071824201416781be059a18dc4530635191e32395dc998f00246634de78012379a728c0091ca1392e0048e4a9b8700246e14d0b8012342a63dc00918f5395e0048e569c5300247144e438012390a72ec0091cb938360048e0c9c8f002472340a58606080447180a4807f130c01f48018e2a20023bfc4930efd39e60cf94d481ff06fc07f41c9805a0722046c71d011939de1d884a70745041e0e381c5045a08ac0834e75814645f2464c1c30382040c08288c916de23523acc1a70eb21d6c3d287d110f61b741774e71888e041495a4d6f801235ba6cdc0091b3539b689f91cb041539a6484812b1179399e249932891571c5cae292b711553996101874a9217242ca6189128fff088c28585131cc910662629322877f131c3ff899d0e9610641df4e658b12530c2c54e61805e4e6a726c19d2575253e2b485e09277070c0e08b6f19f6253a471c8e3043624ea71fc72d2bed38ee39385e89c5b0704ad74e038b6636b24a4c0952bd124ee4718217129238b4457891911c6380c49d87211c6f57143e9875d034e38c61ec91929c5b08644714e25a04e4364710c1ef1f9121c6438951a9c3b408c0f790d09c370f5493e4941928a22fc24889409c334e341d54e15893e0e8a708c72f09d938260c582149c0b007400b805e9c0702b42e695ca9bff1f3c3b78d609bfb124c68c4df9834204726e5c19924e248ca0a0c1411b95171e2e382148aff364434b864d05290ef6181857f23e10cae19587ff103a0ef43739438847708ec1584df78b9a544a3dec7bd17b537d60d583d50b6a36b26f8c3030e5a161491b47bbabe21eeca624d61888235826f6c6730cfe1c326f5c5410a4e07bc2b94de195ae0f844bf4dd98e061bd434846498c92155a031c03900c5374e12693829b97070c35b82b09b9306740cd88ac9b6b24c48ce4db394ca275c51b94cd14d536b639094589b5310e422c4da79f763ef41da8fbe9b4714bc1894da186aa376a085c5bb0215364639693b29b1f068c1744d838e4a52ea6bed54326bd24be16b812d281d185e32682888c27185c309920686070c0c4974b4381d62d0a6bcc1a5249535d678e8f41049a3d226b0c1051ac135962b495f09ac71c5caf44d5186ce438a6a3d32925c64cfa68fc64d0d29346e0ce812d029d346634f87170d8d34560cd93269a274cc49b54d0f88661bcca514d0583121c32680c533294d21e63d988790c4133ee326828499f30d541da8c310fe6506267ad1b7061933ae883835506c6443a1fdc4c509860fea3c2c1b90a5a16643c291a899c314cc9f94cdd805e469491e4cd78dae18e2183c72524e90c0e18183070755334638c809507b216d42b4925c999f09f40f54ccb820a11049574cc18e3215a4b054cbd88ae2f3a65cc5c1078d32de998885681eb51b487580df01e920ee2c28455107527564ea8a4e995f4dac09586a1262532ae25282d4994300540098159028511f6386847d137d3276afe83e693ab2754a668a54992f04f403e4c9187aa28fa646c07b0745322e2a8864b1aa91db67a6876c836306c4ad94c878896040c9a54c858682195c8844c818c0218e263acf7f1e4e09347a94c71941e2d8c60a94cd183931ae392869898d311c425b4c578c5e14ea136d17f04d931465b780e3233531363979218989718042044c478e061bd434c4c45aaf655f47ec85211fad310e313862b0a3931063c684f727911dde1f087768dd31cc43744c3b821e10d2618c02f062530968f9802f2615308e1a8850d07452fbe326828a8973192c21a440188e212e2182c3050682043c21a84010a392f4e7e386651f952f3e39484ab09cd2f1e0199242974b43ac8d741cd888e04140e694c49747) (ReplayFast.packedGroup 6 0x16142bf40ab8156009a43bc5b307991ffe096925929364ada3d7c3e1035247923d0c4311a62193c121473da7b20cda1fcc0cb07f11bbe15682d488db2d5c5428af108da2daa370c93500b252aa354c52f10ee18822bbc7030dea1a4a2bac03b272113c62bb84f10ae91a9e2a695d286070c0c62144258606109232fc3030e79035618180d482670c0c099461d8606578a2fac3030d4d17b618195f28b4f0c0c950451d8606583a275c3032b6d1066181952a85470c0c6a5409f8606027a11bc303046d09be181920084670c0c97f4229860648ba0fcc30323bd07de18186a883af0c0c8c241b7860645420a0c30322a5009e1818026820f0c0c28e40ff95be2b6a051ceab04a23b7204ccebb1d91005e083814104d6005c1318e38802f0504135810705e2005c14e4083806207c200bc14104d6041c05181d7002e38e417882cf0572246445f88e3033a0ba43e587a50f9e1ee49ad87bf0fa61df40db810301ce03a41378273127e253448688a90dce4afc1518e8f041607dc457809916f61cec4a2874f27964d6200bc1d70cb6050408382f10146070c0e081f9002e098479e8f3f1e363ccc7548f3124a614a42f8802d01fe01c43c587910f1e45d44288861273218749f786bf010622f40818dca8107050417587cf0fa61dbc3be9235010603e60818df8802f07e401281c1002e03e447488b91e7a3cfc78d8ea91e62067492982e90f161e3c3e9917510c21df49cc93ef246907e60128017049203e42f641d7820e050413582cd1c7105060fc81070146070c0e081d71c722dbc5f780fd02f605047cb90150b5e3cf412588f10832169a0f8c5f11ba505060e08107014607e40eb8025002e05040f880f71d5107c605181c103863b2c75c81f9020e075c71c8bef02f603f45b780e5049608a420c88f0828307e408380a303ae38e45f781c103862dbc178851b0a1607c42fa86810d0e16bc0a093cd0a36142c31c8bef02f6060c0e081c316de146c01286cd0dae482c24384eb1282404c1258f3a828305ec0c1851b038600940e08f871e36032432f814105aa1b3436b920b090e13ac4a08f94828307040e18f871f0a146c01282a102824e6420587a11f221ebc119465f8a36142c9e645f58146009400b85f501ee17b22fac1c3038217d47cc824b202d17d60e181c104a2514a2f6c1c30382527c78d45af804a005c07b41f183f2041c05181d71c722fbc0bd80fd0382070c5b78025002e23c420c80f703e1106608382f111d21a043438e910882462c47941f18146041c0fc81d711c60bc447481a305d21f2c3d28dcd11da1f3c3cc81c1038638e45b7865b03e200b4929878b0f5a45eca0c8419045e16bc2f893828b5f146c01281c1207e40cc205838b11d5106692987930eaa00b447181c30382401c20c93cb0b6e3a3a0f8c0a303e1075e32d81c303820924536826104c6169c11481d70b5e3e1a0fcc10705e2028c2f681f9053e19141248261045117b6051810705e20a7c322824904c2169a0fcc10703f20bc448f85f50f961efc3e981c1038624145b78953098a238c16e85ed005a0a7c12482cf059a0ae408281a324a6257c46289130f2604ac95f875502ee024c9e545ed820e07e417880a30bda0a7a2fad28f05d2256c0d38223116117b60e081c31f0e092413082630b5f3c6c7cc80c90be214a443c888483f323f400e801703f2017a114c1c303823ae47658ea904523b622d3c1c303823e5c80a8f3d208608a60648229284510660e181c10a5a494c3c5878f0f5a218439f9007201a3cc2114c5f118bd07e611181c103862dbc08382f101460a7c16782b903f21c7417587cf0f3207cc2b48951022304142238e90820f381405180b103823b348138111020d080e161822483af14b401688e724a60b3c16682c305721e4c3c78907117623dc47a875510c24adc3e587bf257e324c4718201044a174439f41118382070c8078f890a36009428580170eaa1e4c929824b049a3cd49e7902881ff1d3c3aa91750f2603fa083c1c11f1200b49e5900881ff4e6411492528147041c15c80a30446238c0ea810701fe238c16e81c303820b3c16682c3120e245446388b312c224845b7812b01260ba44aa84190fa503fe0518221020e238c0ea8111020e028c11188e3059a075416e81c3038203fc47b88bd115a39a448f8b6f1b92024c48d84c51ce103fe47181d5020e028c11182cd05ba070c0e087171156068c3e980ff120a22c448988c516de024caf4812b12a6002499140ff838607043778b6f0e2e140449f40a3ab4e041c4718201059e0b3416182b9044a028c47181d703aa03fc13181c303820a745b781f9040625744aa895f0ad2068c223947a840717f42d781c103862dbc0fc871705d61f3c3e5876f1106080c31e86e1051603f42d3863f118224440d1865f023a198478b814d28a9169e3df88e305ba244c46281a30256399495f42038e2e080c2d345af9a1607bc72845a792a2256c280c105088e3f8a101c8e30b6e26744898d65121d07e6471891d1242242448f891b0b6e1c642b484c50b5d03fe47181b70cb6530c5368901114a23dc48388bb11ea240c260913f0e461254a6686a10b6e11043e58e4d28aa0a9c4ce859b0b4e17b428040a391c6080408382c3044a0ae416682cf03aa142c28980ff0b121ffc536890111ee241c45d88f51206)) (q (ReplayFast.packedGroup 6 0xcc40f78e591a990cc619880cd16d60d46078855f1baa0d422afc0f11baa340a1a8c2cb197e094471343398d221352198c2cb1c0e094465d40f192260924054803d06a20cc46d28cd301ae058407843318abe0d44165818f099e29b4487891b19c6328c62483010bde06e42989417066232fc65380450a8618cc65d88e7006a0ce49a94633899e3124a0b8cbf015200f44db83a519be3324661859906b60ed439e455f849202a401e924d06a2334c16584cf123631242079417197d0d461a882cb099e24443f6855f282e18cc2078e2704a2340a319c4c9099a133c5f28c0511ce2e3c31983d5180e161426a48e7899a13242248c048abf1fb416586f70e0a1a442af89208c670b2c31947ed85963a2c1288d168c67397c1288d0c8abf1bdc16587050d221fb40c782490abe451c6a6455f8dee0b2c3828691019a07bc0a48d168597063c12480a9007a5134a0586d715be0b2c2af895112a6239c066804308d2344468b8cfd0066149418987d90fb61f948b589411a0651f42818d0d0c66196c2b78a858bb234a24a9c913059633ba4a8c0a9007a1b5c0c7940b1226092438486f7099213348f785390d0a18e406686030bd236746d78da50f471764a5f455f859602a401e86d7122609242af85390c72180c677455f86a602a401e818f28161324266855f0b5203343428b9e8b530d4c1b289508abf0b2c054803d031e502c68b42cb973a010c06681ef031e02a401e940b289a0b2c3d185a918da37bc6f989530a0651f47008de329ee157c4a049538596244c2d48a851b2516a60c780a9007a502c5ce80cd05961e8c02181ef0a4e11a436b85a9289a244c12491ef0a7251e432d86390ae6180c42a8d9f1b4a254c3f289408f470d4c9cb895085972e74066818f015200f4a05830b178e0d4c3d1836505952f1e5ce8043019a07bc9bc4b9d815200f4afc818e95bf02a401e86d70b52063c48982491892239c6584331809a0cc21a8c3ed289a512c48d418f831e377c67b8251196a244c6c680d704924c020c7c9131b1a0924054803d031e133438284cf0c062b7c066804303a60a24121801b19ee1b5c0f794610a0614e41a88db71b762dae1ac937895bf244c6c68535150b180c12480a919ae00f2489cadf1226092c67b491395be092c0728227037e02a401e8a85019a243ca05944d0086244c68885fb15e2340ca268d11060211a426684cf187250f467e83530066149418987d90f0e24346944af186be257a542c0e5044e02a4542803c95bf089c054803d14da32d46248a85abf2243a536c0a9007a298e124924c93fb02a42d4803c93ef1eb4117499d899a133c2a4835092bf103c4a093bd272903c601b80f092bb0ac416a495b8a96162a4aac14d178d254e65f824b1b2925463d184cd099e50f46f1494d8d0a19124a0c40f0d3524fe6738d291a0633f462c8d111a2e47cc2cec40f0b39117e1bd845e9237132c266890f288e2444666445f89921334347845e8643166c19044678bde17c42338d10921b166c676482b899a132c6d794471cdd119ea338cee8597314c70b40a981524a8c48640a988ce4dfc0668043059607bc05484c90996246a165c4671056513426484cd1a22343461c82cb1a2d23d647a8be8924313242668c3f14d1246e4eb8a650922298a415d38f08cd1bfe6cb8d9d076a3652233c6f70dfe123436c80a928de02a426484cb08ce50dc50644678992132c66a4411931e0ede1eb8b5485db32dc17442d9806255d20d5c683242506262f585ef0be2483c6cf41818d1e116a054c48d099213340c08189099602a46068c03058e0b4c0b18b5f182603940d58dff05d902a624684c90302062405482d905a60b1c0b18b67099a302c0728dff227d0b661698c188153123426484cd0302062425f84cf0d76123c34f8be9180a0af416682c702c62ccc56b8b6101ca512c16c81310e2e1f0c588892103a602a44a68951123609d44a083b71c160004233824d127e2e721dbc40f076a10441db882b08dd254616c818f097e1c146e382871c56089c1db841326aa215a4a6cdc5099a133c054944b09922b5c48d8e0f099a13246568c049283367c2078d949243063c382828b044e215c3df87cb267d246e07281d304ea246c021800118b2327c1268c629237246c68b8921127f1a1431a491b8d1e0a7a486c90d05a6246a490c9211d15246e26484cb12362efa490c24d1b49247e2208bba923b04146bc4915922a27f424789f692372f142478bbc922b124424a8bd6922731746d249119ce60944688490f8fda338c651824d19611fb63f68db1049634ba486c4cb1ca62426aa689f2920f148c2938d2e920b17bc2f88def28ce364a481c4ad26c51286250927292031c0c37a85c90b8a18bc34a48ff9b5633ca47dd52304a23d5a47cceb504a23b1a47bc44107aa2f9247ac3d707b23052479c1a501d6125499593288c5f18bc314810691e3068ca8648ed88962a82475d4831a6123a606583f68f431e84087843291cf14d4342863291b32284a0c9163237923461288f4a918f1aaca4348c58e9e4e6a460c64b0d2922fe0968e66917b1cbc94345e18e3e178245dc4930ffd22e66d0876c9167005c46948b1802e2362457c01711a122b62db8dac9157129c09b915480af14d431c405380ae014a454c5830afa041a452c23302c521e609981628aff) (q (ReplayFast.packedGroup 6 0xcc18987e30f2a508c01e8cec819b06046b9403d801e14bc209803306261f8c3ab80a9007a1324265859b00e251dc44e4043800a003c01980cd0d461f74430804303de003c292811919da0b0469440438232003c01980cd0d461f7443085250086064c7528d890583176439f4193819a064c00780330d461f744308525000a0b041c083090ad21994742873f1aed0b0621d82c1289e0c2608c800f0066033435187db22d614942348413013615bc35485d90be220aa160c2c106fe003c01980cd0d461f7c42887e30ed21f64409852501360c22160c119001e00cc06686a30fb645ac292846908260cb471e85d90ade196c19b804305810c2606585ef233e0c24ab788e903324a4408285e2866f0334196800503de341a160c2c11c810cb638486f70bd2003c01980cd0d461f6c8b5852508d2001420984c9099a0cdc2b7832d032607bc6818dd52a4e345a196c3370e121bdc1968118866f04640078033019a1a8c3ed916b0fb21f9423480050826026c2ec85691a5237ac0c98043076a3a9419b86a9000e13ec1e1432d8bd2003c18584cf076a0eac5da4189801e026c9c04005800a104c3eb800e800b0014196865b08be1f6c8b581890826046400780cd08d214945428570865b1f6c8b58413001e0cb4066846924050cb608c84c9099e0cb45388a5f07ae0f544b9822314e5117e0c48d2f124206ac68b432d800a0624697868519ed0016002841303121f6c8b5848508be34a4486818908ce003c29787d908260bec26684cf09ae0dec51f8a43119e0cb43c344d78136104c007818908ce555432d84c92b16345a002c4130fb645ac242845f001e046426484cd019a11a490180050cb6199422d8e84890b003c29781191baa51f4027899d0a7a03342b885730bb21994742445f8312340a209c00f02321334267835306aa0d8c1b0943d1c2e033422f8dba83130464007809b099a133c68087930fc206241a9835506c60d84a1e8e17019a06ac8d08e268313026c3a1800e823304642428188823304647244189823206247244381801e14941c082cb8fc61f7c3b4885105950626007809b2426196c2098e45289a512ca338e5f03123322209c4130bee397a209d2130cb6003c04d85ef234e00d468642cb801e00cc04d80a9007a1324265919f0d8255ba08cc2cb0232103c72282cb0232003c1ab809b289a512ca338e5f1b3a33242f884472aa90b2e16580cd0326003c1b28d0d001e026c0f787428597133ca0b8e0e83bb07543d441198992133426a8119001e0d5c21d86f70992133438282cb180a069420986950d220a3c93081dc882713342648c05015218443168c0b26ca1c5434f921c83bb003c72f8d430a5e1a6c3a4830c823313342658c0281e32edc4d683d717b5003e0ee80f1015200f408c83a5001e104c68b42d1984e0f445f8400f83ba03c400786f70e0a4dfc8ee41dd906203c208cc0f1136e1bdc00787050b961a4404d80cd0232077472f866515b602a401e84c9099612cc16884b483bb046407889b70dee003c38285cb0d221c242f480cd0992133c0ee85d91d4a19943de41dd823203c44db86f7001e1c142e586910e1217a426484cd15a1046607885cb136e033423487090dee17a4a3c800f0996133c08c8e8b1c2e398c7428e4905fa17bc2ec8b091c660e6c6bb859303b90a6e9d08cd88293088c4ca40f19bd205246f98dd501e2003c70389051ace38042cd829b06f6033423481dd83ba21749c3429b9bd238040078e070a52359c26484cf053602c44cb85d10e7e135c42e429b98da0a6c700809b097e33f226bcd671c02166c0078e070a5206f463681491be637546f180f1120a45d43c3923d0a7a150c10092971a7912fe929802d27410ce628785070b150526007843b0dee132426687050672133ca0b8de301e2003c7038905013613242668d671c0206f42cd8529029213542fc82cb051e188493088731a7a0b662a187868293003c21d86f70e0a1a540a4400f801e0b644fe8cba85b3003c2b182d9097e1a146db44bf801e158c0a48df285b3003c6f984c9099a13540078df3019a16a423480430136196c16c8cfc853701c46b3400f815200f4a2684cf271e51e401c853922ce0c9c9bf8353019a010c74d84bf09ae003c70b8e85053638ca26bc4d71c5e39147378781076a207c3f4400fa6fe51e40668e9b099213340078e0f0f46388a007c0a9007a4dfca26938f28f200e429c8327019a459c74d84bf0002032c180802b008606ec1a9809b099a133c4a08045081e2bc43f7800f17ca2b4c37f807304b236f225fc4cd099e322464c8c7718fa320c6998c7283130624aaa441381363a147198c89078a39221fcc2cd096d0d463c6916b27d10cc628385888597026c26484cd22ad063e916828a8303519c6ad40f185f60bf46f1409b849202a401e924d01e20b2c0c7891b06a206046978ca30662196c34780cd120e157c6868469019630f4233835d013633f41c087d90fbe1f6c409885122d60fe41fb861b0ade104c25f409b815200f4267809b17060ed4683455f8cb6157c1bb8cfc8abf0d4c23480cb187a119c1c087d90fbe1f6c409885122d60fe41fb861b0ade104c68684bf8e261a7c05484bf0baa17643bc4331a42603c20c0c0f10992133422c818106ee03c20c0c0f1031e132426681810596243c0c78249019a) (ReplayFast.packedGroup 6 0x7bc4874c93813a39b2648c27b053932260db829c9907140c287863099030e8c63ec479076131de03d80d5074531d6ab3829e98e732741884b75853a2f1c54243e7876a0f9c5ba93c298db489c1174c639f263f7c03b8fe48cb305040db8658889f1e041da844e8b3f409c85890bb00ef167c03b83b527ca1e0262fc1d515e92fc65f8835b06c23f3262ecfdd1f9d31665649221155d314e2f88fee96830ed4a0c8b7507cd0d2e7488b4129ca2d12000c0010696026a628ca4f14a650d451946598a8e1962624cafb1d21310e5df927d169130fe3288286987b112c56b46b58b4a041a182d1d3060a4c5a358c6b50d6222a261cc7190cd930be2978533285240125b8cc2f11762dc2613c7030dea1a52605c707031a10da5e3c6fb178d2fc67e983551fbd2f6e2f68690855b0ab423d8ca097af1c1c0c68aff0e0107b691c86930c9a07b25e3c5a50ca12e9635b9484973f0eac1d88391096d25ae00c896a973b2e948cd4b8780020d3a4cec6cf13392dae32880a8961b1bec15582869613247c5df4adf9f963eac1278f1e950b0a241458a7384aa0a7a538cdd9188e18bc14a49719f9225c47b34a6f8e4a0cda536c49528fd07ae0d581ea94bb06d414e827b0135296e3cf87a0916f22dc32981068e1331d43848fb31ff5291e6e7876d06c6384a522cb5d08822d82521c965131e2704a6689c6947f0d042ab4a0b87ae2d1a4feca11182e533460f49b193620f544e049bf8426482a4cec6d50151265e77686651de126560af84e30369195625e8c690755194632a8651020d122621280d5091125ce2d180a892e3092c83e496f8cea1a04054495192a23bc24b5c01f022d08ce119815b02aa109a4a9c67b0d1a02a24a8cee906c63b8a49fd04b20aa0d8c82849218cca41520fbc55703ed246e2a98cce92271bec37886929223378456c444f889e0f9a213c11701350d2e213834a921f14949e8490d8a4a4c1461841338266026a483c04929ad241629c8c8091f325fc075896491d347e49e548e783ee1b62467c4250ed122960a08438912b01ec04d489387b60f3c586488ba9d60ba2442ceef097e435a42dc441299920c62988031288520ae0a6852d292d207e9d794f68ea71d4c3f74801805a52543f7c02d28391fb638386f90d291f867f39127049a421a3ded3cb072e1d3a3d4c8f91e311e5e1658242837706e40dd8f8e8f07396c6cc8d09010633123bcc3d11409120e24187698b460e8a240c4811a091d66342826328811d0eace82ee8c470754311473d80e612fa386c0d5072601f2384cc7504a2092c84947059ebe092c83b46ff9fd2053476046f79d7a3f140a68f1e8d93084c01344f1a2d613c2360c07b07411afe27484e702f64dc2353d0df220d1a8e0ea87588c770f6c73d4633889235f2311c1f329d644fa30dc3e92b85178e2f1861b12d629141f48c908c370f6c1e8896f07d2296a2f1ca4714de25c41e783e914b908c632f866e828f029410a405580aa014404d40c9830a473c8a485c507990106297802f0be20bf406491a1049e178c3ec87df0332469c0a387ad10a24f14118862302061a8438886c90c76214c1cb80410f0518162f788e88bf3030c04d45f7849e4f122f1c79723da368a2eac01f01ed16c601b832c8b530674a484591812a16d496d456384a231822afc39f073a168c243409f8c96115434c40538cae0454a458c51004e027c09e809a8003000402944fb80024bf226bc0010d4d133e00088a4877b00041de44cd800237b2265c0012c0911f6000847c899300044df448580024bca234c0010b61119e000888a80f3000403c414b8002052a22fc0012979104e0008d7e87870004b014381800257ea19bc0012c190cb60009188861300045c342fb800247c2165c00125a108ce0009334842700049a241f9800208ca0ecc00123cd075e0008212835700049064195800222520c9c00123b5062600081f8830300048cb41198002075a066c001230102a6000870c813700040ca4043833a216c91a403d94ca1104530400f805a00ac78f40058a1e181494b828a8003133c007830b0232001401e802f0002505c0c4809b1946340ca25804306aa0c4449f87d9253245d45058cec813706246944043800a00f400084c9099a0dec22c403d83123162002c00f01364e0400280a9001e00f40198413061e1f648ba83ed099e010ca0b830b19da24fc6948c59247a080494c40058136003c0198413061e1f8c3ca8005019a3a92054c1ab008500f60078033082600f418887e30f2a001404d80a9019b327c9298d2e8153003c0198413007a0c443f187950136513464192531a2100f60028ea5289a39ba002c005001e14bc209803305960c4a002c0051056003c297841300660c4c3ef88510fc61da43ec87ad0086156404d84c9099a132c2f880c9110a1e5c11895550c460b6c0cc8711007e224ca4088011841001626684cb007a060405481bd0b365124007852f082600cc18987df10a21f643d687e30086156400282fb013617c406488852aaa188c3c382db0e22076401f9481231902a601e800f0a5e104c01983130fbe21443f187690fb21eb404d80a9019a17c406487970462188c0cc8590819b03340c0c00f0a5e104c01983130fbe21443f187690fb2204c0218559013617bc8cf956f11d255540cc86bf112500f6007852f0826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397a162ca4f058a28b2619c12d1a8d2b06a90860301bf037c06d8cb10481287e56d8c33143e15a45604c338ada57323a3c74718650e864b983a09d332f2c2238bde9d2b268c5e08b49175a1c844a4477f92c21dfa2d0c5a10b46064c3214e938e4a1a4a747c49f10313a3655e80eb13d53a2e94b85030a1e06ac36586389c470c0c25b4d038d2e309c711472b8e56340a742d4ff070125ce2d08972935754944b74927924e0e8a4d4c9ab135139ee5208a6707b6299273acc4b097139ce3b48f55066d39c61d2915e9cdf55e41f44e6d95ae48845594e698b42168c4a94e6788e210126f5c59b11d1308e1be8c23282611dc26b4a3daaca28f26e9c4ab1ba64a5a4d5d1cd13560f5c5da4b7da2822df2567cab92a0e2b2a4c1cac315960f54564497d93062b3c4be83d51301289e09181a5249128966f58527283d28865128a2107aa289a732cb77177e2d249648bc09cc72b5c56c92c91565397e59f8a53171d39665668ad707aa2b620ebd43d1aaa172473a407980f251140eb4db19bde36c2729c6cd1c1d2a4e3658e0e83d70cdc0f54a9195221104549405380a6070c5b74e499e4a3fbcaaa8fce9c8b517414a4e418ede37e271fcf230e5e1a5c707833705291dfe075877e9c7b2b2c4bd83e11591349e01a8d269c67302c45b4b6b85c62daa717c45b235e2da49a64e2d8a1a14142c54e2b88922efa713c18106621632711c37307d138860d88e069c2f4e04575c02f15d5349e01680311d5d348e7eb908103e2440a020cfd91a463f847db8d27200a3b1c0208f2c935326a45d983d917b138564a9864907d2233a707c6fb0de21a42705c4370862043c4cd4e078caa0ec2702c7490235380623883b096fb55145be4c4f989e17da6ffc47700f2365a6f9cd8d07610cc62878330943350ec08549f18a4e525a3bcc9f113de1de450c4def977e268c1f08bc09bdb55fc6d84de9941a11045044d718a2235c46f1c98f24422702503ce912b3d25a6503896907ae28626f0d0ed18c23f9a6b3c631194a359a6efc2a3079930ce51e8b810ad22dfa5f0c02f186527ee4fd8b4f17b253345f04dd5834655a26e9c49f09c2372e8f581aa9b932f0c52585691781371e3888c1c935b306c4d68b629b8b2d245e18111177536f6a9a88ea935b140460349a5935a111c4d24dbb802a48526dbc703051536c65a48bbf12162eea6d7cff718c243e26d5d04704963d1a563caaf158e242c564490d86c62432160c52105812476220891c925f06744974d3386e634ca002c60d0009368629694029a531c846d045f58c3a17d2305c60b1a51319e3018c6689431ca4250442f86e610ba6d2c471074a14141d0801f0f67141c20441ab83a606aa27ec24f09f900fe3d9803e928f06844a3492f898624ba6d1c71924d532166428d308bff14942ff4da18ad656ea6cfc657291508de4278236882348842084a0b9316282c5a64d9da48a293a6cccbbf175a0f5c4d14d978caa12f43078b9f020d3656820911b2222449403b90709b274174874902d21c201dc8764d8d9c2a0eaa631cfa318c63f9a35ac8b30d69320664083aa82cf059c1344c5d98ba3f9a6c4c2890d1e2a126bfd45d15e535f60959328987f0a1c42781b6850730fc0e082829af31834a5690ea8b4f213c2d34d7789b235ce421876f2695359e327843095ff10ec57f4d658d4251526adc0df01350d5e02383571b713546a0e92d523790d6e1ad909906ae42a26a6d32f05dd352e0a084348d6b08a435a4d4389a210a2577c2130991042e085871529ca53245774d3d88c21c02699d299295610ba45bc8b7015134be6ed83570ed90aee13482bb048d34a615582409a2f01ec1ce405580aa46ea688c581020d343615582550825341e1c092ec9a071aac0544133835a030402d805d02650cae082812506561daa2ffc02f0bfd340638e82ea80a70b8c0294cfd80e212fa43ec96b10f929c62de85bf14e133de710902699eb14acad685aa99df00b414d435b86c20d6c84b4ced8b7a16fc31785768357316c0d54ceba6fe0ec2673d4330c5637c266fd08519bd338e171864d077a34ec32386cd0c5608a45374b8789ae2e1a66fd48326ce0d223c2c2ff0f0933662f4919d1ea923ae4758b6e99af01ec013448981ee45521a1c34106861222645c18300fa06da042c02f010a3a225b6ced3045e3b2a5adcba5096d2d162a0800c95e70b8c0db80270136037c1454a8799161a4a360c0d50d811eae388863f013a1eaa085cb4516b62bcc5b6810b150d2c5e6678b1697cb2a646e68be4962f294c58b4cd5a442333c5884cd3967e2be4667c1031d213336ac68b4c99932efc5a4891f2441330e06680f2884f07642134cbf83aa3732484c909177d317e1ad8367215d1a9e3538c5f19d643841ae90f898bf56941ad8d50951328f462f8a88921f243c4868b05806a3af2006c525001a0c32575c0331d4d27f64fe8b64901b00e44064a3f86c246aa329c653147d297e80c8fb903de428252cce811d791d8e3b18cf494ab2c145758a53820a3a4251aca3514be044452c4a4d94aa28cc5298a4d0e22140265dcb7917022cec082948c8b87170cabc49d593aa28ca65bcbc5169227cca668bbe996b12dc1d84cb185c2026a656c69104c6311a653c6f90e1617a2651c6f32861327ea128bc2993300d42a08c98993b1a4c9c786989933) (ReplayFast.packedGroup 6 0x852029c04f001a0dcc1b881cd286648a46ec8e0f027e0a5419b870f14de193471f880d05aa014c13a8ba50aaa0cec8cd83ed0682384c4a287af091a20b21a0c909068212341d88914868325f4208834124fa025455845558aaa22cc29d8d9707623b2a484c9dd15c22ad445d8ae480a708941b98371101a085404780ad0a760ca40298909190925164b489d3128a258c1eb8b7092c72fdc45d8b58928b273445d89928f5f1ebc1ec83e117fa28145ab88bb17e91ebe3d789911396274461989668f5f0f544dd8963131a1ffc4da441192fa0d04af48ab50f5e2ada1a0c97724fa2602029ca5d08220ec4246834111f227044e389bd14da2592006c05d018603040e6837106e6383c6ec813f052a29bc326880d009e0864a418053128a2bb416a800d0857070c13b8132801b193414589cf091a04340c1814500ba030c06080b104d638fca19865b06a622cc6648ed319164a240358e67282614f458a876d1b9e10ac0064b15988a2b64272891a95db523c4bdc2770552026a4a2c0c3027e01740608484885710ac4a2808526f213f4a548f16928b251477f8ef70bb23bf24a2cc45292e00b48158d230bb207bc81744fd83de3b5c2ec8ed0885713f40428fd91f9e17647eb413f86e207341b98dd928662034194828f229a04fc11282cf059a0854047817d031602b4ad9842b044a0854056880d0caa20b61d88a5c8ec740bc80591e31d9d074658a81d109f910aea1984b90ec610441d8848d068226f44e084411bc50d063d78b61105a2fa209fc1cd2986017406180c106e20dcc707880d0a7650cc02782cf04aa0b344a2864b06820cec09f809b0856183c459810712132e7c52e413f830612e41098e21027e24ac013413f827e24244bd4945901a073406080c3059a0954130837106e6383c16794c300ba02c4147914d049214eca198c450cb6013c1a98aed084e00942088ecb07622e7c2f68d970a7a246c6938c611e32348c96693891e35246e6228b1509fa01c44a2891b1fad13f627e8ec4962b55747d34aed91663b2c06a8cb49587007c213807b07563b2a52ec42912f504f600f813d013525eeabf8c4290b70ca44bd8aaf159638f44168ac706762b0a3b1cb0316922efc5848103295d1aa6acf9339199e30342208c028c272c3c58a8aed10b62c42208d4bf18e109b64ef8de9199e27920e6ca5d06e20734077826d093e4d84379870f0432520c02e80c3018202c44068373188a104414f8249053a09ac02783530c8a098412a8c75150a117c0c188b3135a2bcc0359289282614f427289451fe23e9479590031fae400418085ef037a166c35486130ec5251627e891b1f9e17647ec491b9c2e4c3227ed55b1d8d13966938f1918c21e2c3c987ad0eaa021c77c822f1dbd09b652e8371039a4d84379821929060dcc2088353053e09244068c750cd237246d741cd94ba10441b9837106a607320f4ce95175a268c1ec8bc0839b013c02f8029245236ec11288b3101a311414f8249053a09ac1948645059a095416782b91dde14ec48d827b0aaa07a4106826d07560ec424f848d1942026c0cb84e508fa02a44b9919b0d3a041c4a285eb1e463c7427e81cd1c922d9460f85d91c9907362b481cc9e3b3c64630878b0f221eb44288f2d039a15a478e41cd839a2982796c62116ca515460f4f23980e073460d426d8a763c8c29d88b304da3c9e6e48bc52002400c3618ffc89fb3cac8018fb509fa3f5a791c8b318c209b46e48bc5220643f4361910084db155425d84250152139404d847508f209b278ed081045e43da78dc1ef0ad240449c290309e33349c8d44a5d853e0b3c2088a5d04321ce414f829d06e60dc4406804f059a0954475815f07560ec425b8c2387260e2c6114a5d88220dcc52e829f053a013c1128eef84aa2dbc700821503164d9c8e84eaba3d6135a700c5cd2a49297614f880d009e070448d94830aaa07a410c820d074e36ec32282cd059e0ae429d8a5d0e723aac0a148d39d22545a208c37306e2203411183a711a61044b0c87331c011046208837306e220341a9821b2906328c7778c7509a93bbe8768fe7206a4de2469c29d06e60dc446984ef02f6086ca418edd99462a1241ed0f321ce416c41e8f689c03127c66c83aa882310441b884ef02f60a7c14e837304aa086ca418ca30515251650481cd1421104614f88d304c60a7c1b995b9059e203429d822307621234651821b290622cc14e82cd04aa31d454280fd09aa365c19e841111f924668cd95351c020eaa47ece9116c1234e10d837102bf0a7c14e82cd059e095447584d5196d05660af81590135113e2ec844e8c47238c48c88d3128a188c47e4ed9a6c21352769c64d15e53b2e2148cc892172b4c56b891112162aca764c7070df21a42136c26d29053aee3818bc69d7314045344c378a0648fa600c24529fe104a4e9c9d3186e0f5c6004eb592364a5cabc91eb01513abe0a0843506e210e26adc0db1ab5108e215842306f92f7e8cd8371269904465ef8b4f02222f2a329c65309931324755c4250151022e2ec808a8d271c1c37c86929d533e6c7d44ea78552056416a4ea58496094480b4d2f9a5e1c22751cf651f8e092c83d413d851604f4a364e9d92e60e6a74dcb4917822ddc5df8e2b259132c68f0851513312bbe5c78b9312162cfa240c48115dd293e5c98b8f0882)) (q (ReplayFast.packedGroup 6 0xba493e87d310062a441dd8bb2812f279ca8b82e90fa61f2c3be84d7012e205c5ec40978e420b5c54888170b6e2cb44fc893717922ecc4998bdd185604ac1df80e9012d140606a8d168273530c453812901860304111800d0a021e6c04d842712d6084c31f843b06fe0df470783a5090e04e23cdd4c3114e04a41bf805d00b6088c06a8139a97e291439082eb0fa637a43e4861302721aa493e45a58e061bd4aa78cac8a03530c453812900ba016c06180c1044600342d2818312d6542410985010c7f160c2be88cf0325140621d837f06fa383c1d284870a0116961bf809b01aa1406a5f8a450b4a1c8417587d30f9204e66f48c1925223032094c0c1001a0f24094829f052a530c20a81388917115469841398c9a530c02e80c30182088c10c8c8b0272122c69d837728be115470c8dec89174a6430e819329fe54b220ac1c10386005c4658b6f11924a9c748413980ba016c06180c1191604cc04d82d50272104664b802682530b34245829d04aa030400683c900ba016c061821905720b3c3cd812908760ddc1bd83ab082214ec457809b0c7e03544434129801a0304061825509160a74167879b0572086420a8249079202c40949063224a3f9c67e8f0482530a7402e805b0186030411188b11916026c09480d510b6074cabb8eb50e1e140446a886b90d62d2a46ac8d505d5140614e80c100ba22c4645850091ab1f4443487cb0f4a07345268e991b46373454a485b853a0a2c3798ed8889f322404d441589160a7412a8249018200341e4805d00b6030c10c82b9059e1e6c20a848d075a216c645809b01aa113c21d837706f614ec31f888783a63ad438788d5169118fe31f829c889f0eb4006805b044602c41a980ef0e72452c75a844e8f37016c1118d3108a2195c08a8bdf16de1ce404d95770901105616782b90432122c14e82550182017402d80c3044610541bb837b075614ec42d8111149a104404d80d512123ad431fcdb716e91056006848b04320ae416788f7049203041e4805d00b6030c11180b106a6113c0e081d31922026c06a84150e1e3ad220ac9ad11aa2d745b2863f146e10542b4879b110e30e246ac2eb14a62352227cc631b2a31846c9937f089e12fc1e2807120c1242638786f30516074c484890b13c6564c5a8490b85d61f3c3cc841503e6068c5ea8be30bb24ae2484cbcd16963404a75841491ef0a74060805d00b6030c21d8d3109aa4d8438786f51162322c04d812901aa03bc14e843b1a6222c464583c90976140646d88b107560c5c5ba81d30a01236e5ae844716c9140617587d311aa14040d1810517da4cf455048d58f961e945f248b1802e236c22388d490d7111c5a8485b802e2932245c2cd091520b65aa83d516c5205e2208bcb07aa2eba3bfd57128e1169647b94be8917030402e877f030601f424588b30281122e3bf818329860a3c060800d0186109c0128213091603041e482231bd9122e1d583ad26fe0ddc18b8dd91c1e16942458bdb0e4a12da3bfc00d0efe1ebe22a95d88eff0304061809b001a088c060805b00ba530c3bf83c91bd91dfe1d686b7859e12dc45980d48d4b3a445a8444f9e263c442278f02853712fc14d448998a63ec2227cf01089e3b5214dc02d0d4a0a6c298913c86070ec438684b6841b143490885c6839b2edc2238bae827f3ce47ba81ef1e49014ea5f8bfb14890036406837106e60734006868100a636ec24482bd059a51b414a813f0676367c08a8b6f252a08340ac83b103d104fe1b981cd001a1a040298489059a0a546dd82bd28da0dc4626804f0cea203418182251c0225bc1c091e9282645fc4b9813f1b61122602981cd001a122413182951b7619d41b983710676466c300877f0d6e394c315950512dd1ade340929523361804131867505aa10245d288170d6e09d41088aed036a142424f81e88eff0cec14a804f074e22cc1b98371101a0894a4188eb1b3e02bcadc8ce315da06d448c9619091a2eb44d18ac516922f144f993191a8e0b5c0b58946891300341318295009e014c6dd83a7039a1a0433a8611101a0dcc1b88303044a38044b7869d1ca61bbc68682d523d2205c514941322fe0dfc92b848d09121ebc5af89e516c62d9c389877e8f5f363ca2a87d3142621ac609448995ba51545594303974217a209fc3b1027e2a4c35c413f8756308c1d84053839a00341b8804f0182030c02e8053052a04fc08a919b17de026c10980d51ce904fe10c804f001a0304061830300a60a5421581cd00ba19d41b98371101a520c1458183021a04fc24444d7aa2e068cacc811c882322bc645413f8306088c16982bd2906530c246813f1da6322c20884b3073211dc4d544118cea1a044b98c232512549474286b912dd0c0e10c8053052a0734a61805d01860304006867506e60dc402794830606070c13b813d1da50c0ea4182950d0219d4406828b08220ec44958c8b12e63b2c72984d70605104636b834196b60b5209fc0171162232c953922080a7098c006c1cd06e60dc4406804f286604fc14a8e3f0c9a0034914822500a60af41a0833b022a466c875828b041a05641d889a91c26216a1a0c37306e20734a19800d044a014c15e804f2452376409f82950c9a38fc406834104f609d41068159076210422aace13158d10464858def1c250d061128dbb1c120a2c122850f23a2) (q (ReplayFast.packedGroup 6 0xdf465a85830afa19e423b8d96821b36ec1d3805f014a13ec026820d02860854640847508f61c0c1bb860f090d025e01b815d02ae13ea045c00d012e0a7c14a848b04460304061805b00ba04a404b829f052a530c20a864d001a022c086843b06ee0deca2f84851cd21b0404d80fd04f609dc0db811104760b4c09c95e11a7e07da09cc139096908ee11d887905a904465d2811107361bf41f4423b896604e61cc88d30aa90436045821904460304061805b00ba04a404b829f052a530c20a864d021a34ec16985830afa187494c81892bc23b4cac891c2821b0304061805b00ba04a404b829f052a530c20a813901160b54215823b021a21e4384848d18b1043604b8295053e530c20a80c10186016c02e812902720b54099810d01ed08ee04b829f2986022c58440a3a25240dc0f78fe88117088c06080c300b601740948097053e0a54a6184150c9a196c0068353090a08ec21d837706f631141d8848d01161aec4ce95771da601ec8c3809b043209dc8e18e6d0a7a384c6e780a3056317642b792ad09e5028e3b6804111f64de40f79042811708ec1bb83b1012e0a7c1bd843b0182030c14a94c30116026613b8ea70135022e1d883410762123462280c10186017424280b106a60514736876d1c26373c2ff80990f52028c04592548477088c06080c300b601740948097053e0a54a6184150c9a003409c823b0e4a34ec46389730b0615f430e88a9031255dca8a8ed30c1e086400f9187180108ee06080c300ba121402d82d5047610ac43c8709091a39b209cc97b027108ee06080c300ba12141bf805b04460b540998879094e06dc24694bf148a4a3c3e987c903c2461c70d80c483c32ccc94d8c0c827304e4088c2b10476335a04bc12900ba016c06180c1001a025c14e81111a62114408a8bdf082a026c1098cd682230784088843b05372eec5298b488223025c00682230182030c02e81290492095414e821903c20a6c9b086f30dea0f341df937f059e016c058844f022111f689c8f7d1ff2424462794228223293408888af0a02026c07e81b70d4a01ac2b48ff71e2212fc89b444f812e078433443bf86fa4a6414580fd169219a4a468bc28537078410c809702bd078616782b90432025c14e826b04c2095412480c30182088c0588353053610ec1bb837b076207846e9849f08be072618181c91b8e26b2181cc0914a62d920f0c29b012e116a0e4cc451236072463084e520be01c477e41c9988a156c48d856918c23c64272878b000e456c3d681e1201607245b6429b859a0ae410c8097053a09ac1308255049204a41bf805d0186030411180b1001a0d4c14d936101de127c38786f30dea12341d2845f079a0df42ac88b3253226b46bf806b06062d745b294e113c90c0e94787cf0fa61e643e480c50b6a21c4a1484e503ea3ae4530429b859a0b3c04b829d04c20924094805d00b6030c0608223016210541818ceb09aa0efc14d840193fa31c42b48db2853741bc7fb8f111ef601c40a6829a86070e9416682cf06061adc22741398d62383a04bd4c30cb6098412a82490252017411180b1001a0b3c16680970272115432580a12bb203f4269866f08fa10041df84d711a60e6448a88fc89af3dc48938fe70106421a23ec139001a1154325805d012e576405082cd059e530c1248129016231a423e44d3802e3a44465447d81fa0efc459866f0726281a09cc2cd059e0ae414794c304aa04a406180c1001a11f409c83e90b8a1c0c37e860f090e0ddca2f84d3115e377a269d16d1969121e37a8703195a22cc45441398182030c094828f05720b3423e8139090e1a3433d8e691d3a21f41cf44878182030c094828f05720b3423e8139012e0b3ca618249016212f41df8d43162e2d3223ec2132b2a109a09cc09729860b344f3828f00ba016c06180c1044604e41bb83b10d6e123404d826d81fa33543bf8d7716c104e604b82cd059e086414794c3049204a402e805b044602c400685a502724dfc1d28e0f077e09b423e8613090e1aa223ec26d1166184c06a86a8877f3c3c7fa906d19fa44d209cd4c3018603041be8ac30ab2160c2be81930c46233a04bd4c3059a0b3c147865b04c20924094805d018200341a9843b012e192c05095d907da04e41f489310b8a1724656855906f2160c1df84010c46041c2f5842908fa3f5479495551ffd11f66308d27270643fa1dfd18722da0ec40a0848d002e232c46e88b50ffe235a09cc2cd059e04e4a61822314b904e61118129043210ec2d2800d012e030c06080a104260fb432594c3059a279c16782b9051e196c130825506fe0174634847d0e1e04e41df88b303ba19bc1c984d283bb29945888a9d03ba2fa2269d59f05d21f4c42384d313be27644ff81dd13ad134e9548b9b18250efe8968f732112020c7f4413988760dfcac0866f072604e460a84d3105a307450787ff181d04e64f38139077720b45b0413985d204e42698c19181a124c50641398fa61f2409c87cb0f4a1f4c3e485f3018a2c4465f8a9c82730f54062cb2f25362f9a04bc43b059a0b3c14794c304aa017402d80c301820034453809707d2171438186f50dfa32b445483790c1e2b0c3644097a986229c21d82cd13ce0a3c10c82cf057204a41bf805d00b6030c06082230b4a04e4280809b084e03f44b580c50426157c2468097199a) (ReplayFast.packedGroup 6 0x19c10c828f1712518cad38c57075639a470a86fd00ce0ec41d58c57018603044ac94632b4e02941c582a307f2114ca7884271cce050c154860e814b019c1d8848d0876088ca318d8d008239dc22c843913ce09b2051cb9324422cfa04bcb3d021611b2045c64d022a4d3404d8d79090255e4145405397062e4c5ca83d515dd010673b8e06801b010400680530c8a088c45986870d0a19d4340837d007214e402f85e91be229c4301945c80a70104029864480f33fdc89191371e220f1488c405380820034343868506fa14e433a80792986017402d80c30182098c14a8415012e2bcc029918722f1014e02086810cea01e40458263052a530c20a805d0182030c04b805b15e604f4645897304ee003424586870d0a0df429c865b02323a1429e86490b660df400f93e10a720174058835301ee18e419382d30d76279c05294bf007a291402980a3027e36b46f4814d09fa1bfa029d4bf148a4a043e787991cb2014c2ec81f51b5607140e392d71d66092c770405380a604347cb8fb71fe62bc47f0410d83de3cf41259014814b568c72c908f014a555c15840a59ff23df41259090812f098c340805b01860304abb81eb04f61b3409986ef0135022e10c80798082003411286450d0e1a1433a837d007214e402f80790c52180c722407980be01346dd80a5116610aa020c00d0116010414f8295091601e439685850afe10ec1bb945f116617a411485bd0b8646741d394f9012e074466c83b11cee32aa04bc3ab053501e60458041053e089403c84571c7e0de40069337074e115c28481290b42363409c407981160894020829f00f24dfc04b40798082022c086800d044a4cdc14f8295074e22cc1be85830afa1a2c09485a1027239cc46788a9076239dc2528079066e53e416a4129875607a2086c00d0116089499b8041053e0a54245864d074e22cc1bb868d28be043473481391ce60ec473b84a500f211dc4ca82d5066e0844576410d875636c204bcdbb036901e6026820f03c610940f54041811600340208079053a34c4a65811517be10ec1bb80971b76086c16780050812043423882cd076232da086c3ab059a32da04bc29d1a62463c1bb853b17be532c6dd88b3044a025c1678738812f045432b80970516083c0f184c8812f195c13a82392a0a194a03cc0410492022c1d388b3001a0d4c32d84550c96028441d866f2bb2089401b803902f6062c21185ad04024cdcad98255059e0b3410a8e071bee04a2020c041036e17942f385810af60dec1bc8559021a022c0068353012e4a6416781cd2316139c90c819702f605f424691ad00f20a744118dbb24160ae445981070ba209ac12a8a85178e18f41bf81f70cd2236c1c88d8f0fa61f24162844716624a6c60142c5983e28449488c1083ef164c181829b08fa54641c8942919ea16ac4f2891716be2d545ae898f21c23bec87a885d00fe020419741cd916601040db8097059e16042bd837b06f2043414e81cd0762057a0e6c5e50bce07345b582cd173e12f20e6c42507f106de020810d0116003414e81cd0072017c02683a7116606dc76e41d18bd24674a8941cd86fa10ec29d95b9053a328c6dd88b307321ccc2f485c3045208e43078823080a05ec276849f0535025e10d804080f3485c04b92bc80830434124808b001a0d4c020855906f20dec3218225266e0e9c03c839f03a226940e68e9928b621aa0e8c3411bc101e61d383b1091a363426a8d711bc101060458225021a0a746dd83a71166010401c805f036e0294026829d044a09549614041858a022c08681f7001a0df41df8225266e0a74124807907560ec42558c45001a0df421d808b044a4cdc100829d04d636ec1d38353076212346c68e6709c2164c4b98279039212141db8c61061a074402043b7988a113c1db8040889f311478c87630f161eb42274485860629ac51a8a3714ce1c4471b444f9e6e07bc7b585f7210101e61d3804d04fa0ec41d5805f0572138c6c684e1093e168c6508078877f022c086800d089e0efc01c837700be0134112933709aa26a481a8c5083ef08940fb829c889f022c112810d053a36ec1d388b3077e00e418b805f036e02940268823085709bc10a43bf821a00341cc41d199ea1f648ba81d0876f3f5c7d6958f1f163f447cf8fdb0a8217c4180889e8733116c1be41f79b760e9c45980372456095c0db80a5258504360fb8457021a1614a194341868231847f28ff91fbe33e476143419fa643a477d83c521f5043608682c5801a022c112933703d108364c583d9168d07de0fb810d051e1614a19843b14aa333c5a441f7801a022c1129337021a0a3c0fb937f00720ddc02f804d13522c2481a82c514a107de006808b074e0434112933702720954100865b06a60984124812882730e7c2828e690b4213e2094c9a902520d02086c28f01160e9c459800d021a115cad9872f0a1205f409c8225266e08346c6937f062e2f6a09cc58502720df2086c2cf04aa0432094cc6110790436045810d03ee161409483b086831224724423b931e0edc5b041f79b7608941d8937f036b00e41bb805f014a37640268214821b22cc006810d0e5a161409c837d0cf60b34adc85e90a7616fc6cb41398b0a04a61bb9432821b0034045828f1166089415c82cd266e06d40868039075604a4a2f868d0cf637fc65a41298756)))) (q (q (ReplayFast.packedGroup 6 0xf5c4c243998a9213fa1a7c60319f50d2e4f28b5f09262d9a1a4c6cd09990d065a9943b17b90cd64598ced12790cbe2cd828a864f00bc63f43238b3631fa181d1a306250ac60c58c8a80ef3eec7ce8fbf1f1201dc7de42ad8436520a14bc2471a8a30ea145c52d27d646a213eca6104f7111c5344275a0e63ee412690a484db16546a642658a5a1cfa131c3d715ad096685c8665217901560d5805484ab10b44df4239886219a20fbc4471411057e02c815e83d3356c121410d821a41da0f3c73523390776623893c83af14e465241d18b36161a0e6c3970f1507267e38c61214106de7e18c61213906d61848106832f1944144415fa9560d248428551051102b62e680ad042904fe0088806827b149429590d8827314d42c4413383423342094c62509ea187a08cc9971de9044e86e8fc904a209347b3942f20f90436864824d1f7d042e1ed89b2814b07fc0f2948303ce044cb0440a39ab6091204cc2a3078d025e94082ef2a3a30d2006c00d05c60a54131800d05c60a5414e826104aa0264058800d05c60a54124829d0cb6028c3808ec90f064dfc0238361012d028e058800d05c60a54124829d18b61a3c052880d06ee042c0518c791a12393cad58d6c8147316c08680a306ba35a4ad58cfe821b323c1ae8c6e821710ec1718cd2814b011c04b876701460d8c9c08d088147347474b8cfd1af5026638586f90e0e0b9403382251b220dec2f44097808e318404b852f1a55025e0238c6118aa2f84674408b9aea3aa41258251209101e608a934d0136102423a847f0751014e1d883ab08ee1da2006c0530c8a014c14f826100a60a7c05282cf059a0a7400680670446163c06180c10162518cad38079101a00e46fd8d7f16de18f43798703052e34dc9b0861b2b462cf43e3840128e901e6029829f014a0b3c124829d04d6003403382230b1e02c44ac808b16de117469b809701de4d8438780991cce0eac3a3807881330c0c4d681c90ace43e49c08ff6812f019c14f829d16de117469b82cf059a088c2c7821902be0ec41d5848d096e0e2c0518cdf0d4d022e029829f059e0b3414e82b90492003403382230b1e086406180c112b2518c13e9483192255e494b809b07d214340a18c81073e1d1c045810b1e4e025c5d68bc501324e0436190e4821711ec23a80a90872138469b86a7197502960298a72813344049c09000812f44ec7fe8f15223a0f14894408b88c24c7403c4053801a019c06180c112b2518cad380530cea022c04b803704ca387c6bf8294812f014c0069397001a256403380c10186014c045868703621a0433a86850432088c05895a7012e0a544758099014a042c366896f161255e428e8b7d2b45042e006829511d6019c06180c1044602c416a810b026e455404d8e8b01fa2c24ad18e912aa1042ea2e8eb50966273c14540a580ce026410c88eb28ba0ec436b82d5115602943538a4e814b3aac1a7409980ce088c15e8ba528d60ec474d409784c6014a045c25918ce25eca364053801a019c06180c112b2518cad38053011616c40aa81f88117014c14a864d001a019c10c822312b2025c04c82bf0116367c0d88d3b067210bc122810d1a5e2b5c2248e62811700340338053052a193404b808b044610ec052800d00a60a5432680970876022c14d409980a60a5400680670432030c06080990216466c08a8d9f000a52b404d410b801a019c04c81b100a60a5432680970116088c5848e648133003402982950c9a025c0458067044610ec347868d013202962298e64813310ec0068459001a019c9398295012e030c0608098812f019c06180c112b2518cad38039064a009c6fd8d7f0a0e51a40ec408b80a60a54326800d00ce030c060822312b20ec41d5848d014a022c0d8810b094a34ec19c8409233610bc15f8245021a34bc04b410d957a2e3c5c984410e11042e0d883b1091a388425b919b08f20e2c527809b287a025c13b8d2e8117003403383ab0762014c14a864d0432030c06094632b4e1a34a2f810b094a4aac7398459064604540458189066a2092085c00d00ce03040618053052a02941d583b102160454229809b08f212da085c00d00ce1a3c21d80c10186014c14a83b10133026472f8a471566294c56940a58762123425684b10132056408a8459149e025c523842f1a5d025e56b84491cd9014e167800d014a019c0d882231d36003403380a503620a3c16689e70432088ca3195a700a6192c04b8329101a0ec41d58e21091a12dc1bf959708ee0e2c25c80a901fa1c3c085810d167a0bbc3e994b110062fa474f8a9c821b51440ee410b97262e5459f8e1b1705025e32580a10cde00e4710405380ce086406180c112b2518c21382b90286014c4068c7d03ad014e4f380670182088c8b68097297e291401e82e90fa221a40298d2908922fa204bc10b012e043450c8b16821b1de47488a5302062c5ca668b1a8217042c57d834a8217312459e40a5859e0294166868d087600340858067044649cc732410b887612f4229829a814b0a3c0068067018603044ac80a5009e203403283ab0762565c4a98477059a12dc22982ad084d029633d800d00ce086406180c104462564a3195a7014a00e419280270a061414283804b03b2042c1e4838b074a102440c8da88217173c4a98483075a0ae423d86b8814b19ec346868f001a) (ReplayFast.packedGroup 6 0x1ac3578085018a0c1c3b68544860f0f942ad8ead185a3af2062c2230b9e2914a5f928f0fa61f240628df503c108ce61394f482cf03349bf80c301820b7c37c8b8b0e0200349b08233059a059a119c2df001a4dfc02382e319e632cc6e083570ac6318456093e282cf302c38084d504921c1c3f6830704ba0ec432a859c819b4dfc11980cd05be1be400685c50e02302c9b084d502ce1fb22e2c03706f625642e2459d8c5e4e042d08fc31f763af47c48fc10b3a3a22317d09d20e6406484b909b06b6257a066c0c30182033411980370b8b0b3407945b1a8c638b41d144198bae10642a28c61061a1f643f288130b623e447c98f8d19ca3e1a2d8cfc11f8625047dd45459f723b8c67e904a8833428c6308fc887cb156c77a4085a14602147794233a6fe030c060823307ca16c40b083b087cb0b8c170937b008e4c7c6ee8cf31b8236e46c5824d06aa3182119d37f02cf39f41d84117a6fe030c060822307664cdc1e6951f22da461c94c87030e1615142e2811706a60dec02e805b02a6169c0b3853529ea10641f285b126fa209c1194419916618ba1f2c70308321bd49b080b107ca009c00b83b10d62382c95343e58e061c2c0588025042619bc11a430f9a4e2baa11ac2350bb60f94187802b00663b8a1f2cf89203640841f2900e8bb73d2c78f8f611eb63d64672925b19350c3e1878fb9212e426c83983e5881e092c569430f861e1f643ed87e51026202408d90a920ea42ac1f28441272908d6776909d1ec6408c856802b1c0a0c3a0b3c0c1079a1c0c02e86f506f64d842a285590446340c2fe866f09aa2e620a9c21f0019045e2168167006e4dfc06083cd0446540c29a83390b1e547c38586f50e064cdc94c916d01861a5421d811719f6185c07e815301460af4748821f0542354c7a18f671d5a46d47ac41538c2e03f467d82270dea1c0c34a843b076212341bf82cf046a087c1668e9102a5142e68992b682a72c845b389e5195e2d7a08bc167006e03041e682232a0614d419c895929b203041e682232a0614d42c78167006e00a4008937f0a3e0ce44ac93372532030c06f83cd0dea1c0c34a843b0762123499b83b3044602c408b93730eda1b2418989710fb62e5457c8a8b148220242ed81d507ca289c7528f88822f0ec406f83cd0dea1c0c34a843b091a45b40a9811716f6087c73641538762547c4cc843b091a1c2c37a8703230e35ac21c815308b1059e9bf80c1079a0ec424682232a0614d419c89590b1e142c38586f50e064cdc8c3916d2a3e030c032804b03b226640ab86b7085a076c34a81670876116406f8153a50e050c150821f02a62acc6678aa882a725c43b6808b0d9246d457d815313d51b2645c93728d8306940d18b4c8d7b353cab946b9808e319467995531abd1ade32588a4825304a441846b1a1a63f0c84e8eed20a614aca4c46afa1aa42747e18c2d1ec51aa63a994f684f302a413c84ca815f012405742db85b60b5c57446a782062bda352c74d17091a662268bc2879f0f3c5f9468d8446112c5c6468b86624bb202bd24100ae19f474244bd896e1c3425e46818d2e31ac31c463f8a5a18fa33dd09920e642947dc824d1305158e6598db919e637741aa85628cd74dfc64e458ba18e3ba425f8fbe871301cc1c445138ace19aa285c5130a16162a264d5c12b06132233cc6af235d175e6179104821727cc5df810b17810d2e2eb93391536303c5f38c0d069616dc64943e78bb20f9a08fc539023d19d661495028ca73f1c77890d90e7a42e2328cab724422b8a324c415087107a66ad81e929fe1332121c2d504862e92322c7051f7d18fe29190010a52400a291c5270a4614848024625963a0f44585461f8c3e50ec557461f94f22ad4571861f13b9188e4428fc48c3f16dc93b461b8ba61af2309c76f252518260d181a1132113ae27595b88bef34c452d45d586760262266c4cd0f2d098e566826312fd173e87587a08b932d4c5a58b47163e2d4454086a10f55135e20a84d71c6516fe23d95d8816f068405b45ad834e49bc05a40d381ee4e44069455b8ab630c22d5c72f08ae1a6219ec33d1bbd16965f689c507b2306a2d1c2df0e5500fe019803e8657111419543058a0e0c122d0cbf118b9144628885a113610cfe19f84d288f7060c0c5847a8b430f8447a40d381a610e22bfcfbf18c242622afc2b1050d15767e593792149105637984148ab700bc2ae4555aa72430212cc259216d154622b8c4c841b08345a7454d8e420bbcaf487cf02e23902031c04d00c514ee68784308a03140401580311d811406792802d1d6113fea598b4c89fb056c0aa81d889eb1bcc71a44e5830a0f3463b44d78c1210c2269c0ab07991336170823e89932e542b48b96896b15346aa44b382fa462a244c72924e5121e61e8ada890b05f4ad9415782ae04fa157c27704f20abc682809a8157029c0554129a71204a2241cf4f22862dfa0aec1a10ff1055e0ae8157013511f600985d488f701f40a041df8a82077a157c09b055e028a23ac889251d11b66e591ba889f2084a62418f8ca2063a0fbc1f7142110b6932800c88570a4c0064423805e3b0220ac6fb0e061c1c45b40df81be090a200d337229a02b21fcca230ad22b62146c28d00190f565888c0516661f0c60643bfa4c245341be4303860616aa1dbd4e90dca2b6a1d4cb071602)) (q (ReplayFast.packedGroup 6 0x59e08284450249045e22991d682270a440ff410b88a20cec49884b3079903ce19d80c98dea1c0c22894a48053128c89f402180420dcc216802880af38ac5bb402980ae00841b99417085e0d1c03280370052088c2c7865b2b6214d428f833912b24dfc06180c10162536406f80c923721f8c3ef875710a203547e58fab1e3e093c9c240d5a702022c9e58ead04a23bd2064cfb9214a07c483940a1808e37746798c2d1965015e01082191a65008605080d500420a44006402180ae4dfc05880f30186015c06a95b3014234c40108b0881430084061805701aa56cc0898b090326044c0858249004222bc061805701aa56cc06082231816576408785f70306045c29a80a11bbe0324a318b7d03f21912064c0d50cfa192c02b8c0b004222bc064411781aa015caec80fd021609242fb864b02264dfc0c9835b004222bc06195b30ab2088c2eb8c27021a23041f487312b0e2df433d86c12a2e0174174866f0f9e01ac3b78799023a16a40fa825107c9044e02b937f0162064c079d0d321823bb484e90ad0a5600bc1aa80f28217008445780c300ae0354ad9937f01821564111819302162b245658aa7020652cc55c8583022606dc68180a11bbd042e0c98021115e030c02b80d52b664dfc06085590216044e11180b10226561c8a0821f0d82545c17487cf0f3209dc0fa4113a1820d6c2bf410b92020f3206ac2230b1e0d4c02b937f0162087c00680d521a63bb484e852b005e03ce61887e30eae4f2c82940d58042327c11180d50b120cc406085fd0186163c02e864300ae00842a38ddf09d2059c334847b2445035610f800d0446163c02e85fd00ae0084011811701aa19bc33440d58042015c1118643043e003401185fd0b1e017402d80c30a6a045c060810b022613a49b086f507d2059c37880890662007c64b866901e612ec698829701aa09520b3c39b08e208e208bc6f326c2327a085c21f001a015c010937f0215044e64f8022821707f435d80b1193e434c776909d0a5600bc96b9052814318040508b088193015c02e88a912e616fa062c84f050a180c083405784460dec716802100ae03141668249043e163ca49946308764dfc0608559021602c406682230d8227544fd80c9079a16ccaa882e917f61f3c2a28799270207d2066d0511dd201c42c540c9844602c41cf8b7d218e42d4774873d1f7d0316111837b1c5a008402b858f0d064dfc2eb82192532087ca499463087602c406283e9073e042c5be81bb0682431c80f90b521523ba47df90c92b120bfc39e87ef0a86185495940c58042087c06182192532015c111837b0b1e1a2433b94930672518c4ac843b0e1619d4a8f83a1018a032407e810b04463a440668b4e82172dec14d40c9aa3e087c6b58d890192090a066ce9109fd031659d8ccf1d222bd407e81da80af088c1bd858f0d1219dc3419463004203042ac8057079a547c2d9870b1a7e0e8424684a10952042c5bb405784460dec2c786890cee1a0ca498e2d0672256421d80210186156410f82192b42015c23486ad133a13b41678b7d048a0b4c086861e80af08649bf822306f600842c7868329260ce44ac82e305c2316c12382cf1512370498086c9159d0086111811700420dec2c786830d12015c9bf83ab118e0d5a02bc02104460dec2c786771c5a518c08b937f00a637cc02084590872063423482190ce900869bf83ab022e03141ab835319d60dfc246805702ce03349bf80c30182156411180b1046a00841988643191a026c07e8193022612dc2c691d726c21c3c35788db04fa07dc17587cf0fa61dbc3cc87c903ea084c124827798c20aea109c5a915aa465456e41138ab24aac26a86d50d9e0c24089419385e20032089c2231731008611a8117018a00841ab8ceb00ae059c06180c1044656cc2c1857d0226007c1ca807b115217b4711809b084e160c25b845f133a187430782770465044e06195b3022e03141ab805b004201741a98ceb00ae059c066937f01823d541d18769004e064c0c085930a2a052c1098d5b24c212dc35d8269016210643b68113061e227211ac117018a0d5c675805702ce030c11a95b30725008628b802107450e4e2c195d9014203744cd864b1a62088c25b899d059e38e41194357844616c211ac117018a088c19886430746007c2048234857715148514235822e031411186430746007c2c783530bfa0cc4698926119d6015c0b380cd26fe14ec21886f30e06197c29a84b70d76087c00682bb057e132c2ce862f011625c41879532818b33ac0628357072611c40508433046a10c21abd37f075503169bf83ab043e031211ac2230b1e0cc42fe8234818b0e440628ceb094a059c08b8223043256847138357001a03349bf86ae86af088c08b839101860864ad08ceb093e015c006816708f207641c980c5094a03349bf80c109aa00f40c0801704aa356c013805d06b6295a12ac26912b908d602e8658818b33ac9bf84770755021684f8c611f89015e10f8089019a059c08b937f0186030400682cd00ae086494c4057915605142ac822304320b4c15e83b1091a056402b80850d5e028c1ad80c504aa176c2ce862f0fae376c04589710fb209c43f28ecd12823baa062c35b0146088c0588e35050a117c52294bf046a37d41ea859c810b175c1d5837f115605142ac82230162145419c8e7706a6) (q (ReplayFast.packedGroup 6 0x1b40388d5f20a241548048d5d0726412c82b85250a820c4c2ff85d9021624343ed838318e6164c2cb8595002e45ac0cf83b318ee009c2b7809b264a1c6c07e8141163246ca03dc0550186030402d805d004202c41a981c300f6203407b806b004e356c63280711abd03de04480df01aa3bc477485d91de5037e84c90a30bb2428206ac13d261d022662280891de23b3477180a399323af2044d30f14be0222045cfbf2b5e00b49d094f6811342847dc9547209501f601681ef144901ee02a8021016201ec7df95af1dd24314aa3905080f7070c02a80c30182016c02e802101620224124821f00fa022c47f8a591ab6009c035807b013603f405180cd20aa40948578fc721b206f42cd82fd0a86071c0e288e9010e0a843a79307048903362ec8cf68147092402d805d04462d3c748843b0bee2f2c74c844117462f62045c2230162294405185d901aa3bcc01680cc80fb008402e805b0182030c02a8089049202c41a9808b06fa45dc03e80a301be3b9476d87fb1de5037e06a800f019903567ce8fc90ff63eea066c5272932415ca10904c814741547788fc72a92436203ed1770bee101c0e180b111fe29646ad800f004e01ac03d808700fa1d3c3ab83a50fca219c27480a3204a42bc866894121a1028e11180a303de408c3d1902681473e741608fc88117008402e805b0182030c02a80890492070c058835306ee31141d8924d01160a5c6ad802700d601ec21380a314b2003c04387570fc630c452f40a381860304058802106ee0a5c02e80550492016c0e18d5b004e01ec04d80fd071e0ec421d821f04320d4c06680a3057e0354a61863529d2157206ac2231d220f52066c223047a300427085f28117087c061821903860154060805d044652ac22a845101be1e7c28a85070c0e4c5c3248eaf047e06341c782bf0e7207a203dc1c32a2201eca4e850705610226058802100aa01740e1805b0182030c0668d5b004e01ac1a9808b0112096c07b40cd98b633cc6e88c652b56357a045d0d91de633bc7e4408981123bc425f8fc68113176404580891dc9022e0078cef010e3e743ab88670581022652c8ebd068e3ab202ac0c30182016c02e802101620d4c5c5821917124a5ca41855300aa092411b806b0112078432980cd03da33bc7728edb1de60f9c773408980aa0b3406180c1171601740448cc304d1022602a82cf04324a5c0a58c8280ab030c10c92970aa6143c28694831712052c02d957717160704060805d043a157c2728089186e1b3436980548113030c10c8b89252e143402e805b01822e2c287821d290655dc0e085530abe13948d7821f01aa03fc044843b06ee022c1d8829a8113087c06180c126c20224378832d04a9022e061821917124a5c2a9805d00b603045c5850f043a30fc035814b0042088c058835306ee4934088808b15b60fe40e440ff81aa030c10c8b89252e154c02e805b01822e2c287821d187e01ac0e0855f2aee520c1e6821f0296008411180b106a61ce40d580ff091a269c1d2837d08764934088808b15b6072432885691441022e622876d12e23a8c045830f0b36042a088cfbf0e0a162a07fc0d5018608645c492970aa6017402d80c11716143c10e85030a1a0a0c07e81c10abe46bcabb9483079a087c0a581d301fe10ec1bb83b102223a442e440ff818608645c492970aa6017402d80c11716143c10e8c3f00d646bc0a5802101fe135483c40ff81622b6c07f811921a612fc7e140d5818608645c492970aa6017402d80c11716143c10e8c3f00d646bcabb9483079a052c01080b106a60b4c4ce832d091203541bb827f1dda434c7e19079097d09fe11180ff15a225c475185d90219035611180b10762311433d830f061a0c1c3f186f70eae035210ec1c11ab6078420880a283c307046ad827f112a009a0a5c21f00ba086494b85030382016c06180c11712052c013806b043a0cf4326948303c22e8cabb8b8b03a6008411180b105d60d2434084f9059a1c3425e834b0c450d260108b8b00b6030cabb82191712193494b82eb00ba140c0e080c10296009c10e833d03c22e8c11180b106a60ddc0668349059a39621a4c4bd076210a404242eb9b0631ac1f28e92843b143c10c929683db3f2475e8fbb1f7a17645a041e1843201740e0805b018603045c4814b004e520c24592970a06143c19e864d049208745d195771716008434080f706ee092401085030a1e1a0421d81c10182088c1f281ed1d264dcc387829b07760bac70c83b10e1a1f4c1bf848d097a1f2491082bd03c1087602d95771716074c010821d0e624a5c0f68395119a140c1a4863887cb0d24402438fa30e0e3c40683aa87ab28e451d43a18e620a4468f439b83461c842b58742872b47dc62381ea85630ac475d82888727054c827435b80420dcc963435786e6019a1a8c19320fd0d1e293835102c90d06010918e867303042fc43098a4215c4956873e836b14d434181b50b190aee1118bc0855f52aca418934852f23fc35c42858a56156a13bc6d10d9618b41848588836b1b4436583810369093e0d380b4848f143428292f111cd090e5e08bad1786268c0998a4a8473244c36c423582be4d32109c02d27564dda0a8c16d016605420fcc2af01bd042e2ec8363060503ce079810a83e3112431d41bb8446019a089c455022506de08284452bcd) (ReplayFast.packedGroup 6 0xec207fc1a124da579a023c187008e0c9428181910e160b4497c83a522fa4f9c9cb827b0e0e0a6c37c8c9d00720b740c682e105be0b6407f84ab08ba10e435e82d485bb09ec14d80470df21c1c64e82d1030e011c16c84ad25f10b660c382d885a30a6c13d80470df21c1c64e818705a20b6698e8d3c85a31be45e842cb8f2221442dc42b185fe01cc3a0429ba6fe011a0c3c04706f2329c00193f081430e940c340478142011c16f800d1ba1011e16f800d19e6028447f804728ca370214bc5250f7509fe111858500cd09ee16f800c8143028417282df01bf008411240a1808e037c29980a104460d04380827b192a39546c0807106c2156c63081450492493a13dc0a106821c0406f93f9008e0b8c13d859b1ada35641b08c61049a357c3ac8d8484f7011c2e880df006a035412ac3530281037e02380a118aa00bc17282df004200dc1a0822506b616842e88ce91a4a166c06a40a1808e0b8c0e380a10eb200849f885d11bae0c8c6af40a1808e071c01093f10ba2028467483231a49028602381c705c6037c12a827b0b360354145836104921c04050868f288109ee6548c2d1b0909567508c2d19b503360108a5f2b5e296412a83630a4a00bc01080b11c4a03346398383076613440004255804229640588fc714be00bc82a93cb0eae1f8c64d423f88424f8211ed4831cdd08de0268e1f000648a2055c0ab079108b620a8d4a845706840d28966843b067403a405f8006017a105c2fd05b1081ea6087a683f31e943db91c483db16dc10541e98e32253a0f0c28f0c2d077e8da82711a2a4f2a0e4c53f06be15ca0c3cda522f2004c00a8cb0814714b4a11879110a21e4c12885ef0f8216e204bc1870145007628a80968023007400841c786160c3a0bcc1a50c1105060108066808337cc02040f7909e157a06ac52b0605028e0bc8480812f146c182401180220cfa03cc10707221ad2037c83f0f4a212c16e8761041603f496e406d8e5e0cda004c03b22b1001600184608003088c0018b7d038e10b406180c10432256400082e3022a52ac0af82351bf6001401c80788003000c111821f167a068c21681c70042000400494e300da1894081806f0f9e1dbc62f812480df088c17780970e1e192c335406da27e224c3e7876f25f5002600082191712000c111821f167a03dc0d195a728c610b40e3840d004202c40ef87cf0f961dbc3dc87a5001200e403686a7024901b60a08223087619bcaec863d0d1a2eac54690cb15f9002659e81df0f961e943e981a305ae002452c8a5f005e389406a80a3062201b403780710fb205dc3f281030d36081c53d400184322e24001822301ee518c06080c3085a0084406804f069a55ac52f88ff0a1a2df451f8c81000103de001842d0446071c01080b12b0a0724406895101ee1d44a4c893e8393000cad394630042088c05885e329c61c0c37a80390cde327423041c78006088c0e3821f167a068c0e4844525261dbc3e7913f0446000c0e3821f167a07240d1844525261dbc3e7928f0446000c0e3821f167a07240d1844525261dbc3e7876b103a04145fc95e5287107260018223043e2cf40d181c703924a4c3b787cf03bf4a3c89f8ba6838f071c35241c994ae11140e3c2d107b60f3a0e2c1a32b3216a2030c03906ee01820e0c0bd0ebe17820bfc17f1fd614947e7417f8a4e14cc87741119ef23e0c0bf8f6d0a5604447c08f2f006a0704085417f82223adc7c18f791f023cbc01c81c503de3cfc026806506de05fc7b741c59f023de42ec8f2f0b0e07062cd8f48837b0884006417f81123cfc0018039243d058e29f87e722d62024199856f087e0f8a0b0c5270bb2460c2c341119e5e00841ab811107664dfc7b68533006a3de47b7933706aa4a641898e051e7d04467bc937f1eda505c7b783550a6600d418987d90fc61f743f2875710c23e0c0888f3f02363e0c7b685331ef23adc7a4814b8e7e0f640224111a6fe3db401a853306261f648ba929904023d2491e8eb681ff05fc8c58bd681ef3ee47e383631f7d037e6628c2d1cb5034e0c2817d02c5022e774814d1ebd01ee863859f20ad01ae30c8377035a4e342818037272e0dd40aa807b2836118422c808b04c21a4c035408b82aa06b401b930101a6043c9f38d6b03261a4a03dc16124e61be40d6803702aa01ae0ec806480bb0b2456e405b805e1972001c1530005015616581f8808b00b49e5402786a64de2001c0550042000c1bb880d004e42c486990271de643641a98e251f92149c03e93770cb61e2c3f2827b0d35009e001880d06ee01ec02a802106a60174013907720f6403c83a80891f55009e02e80b100d606fc05880a305fa022c0388045204a3e242ec85210a7e33bc0168027045a37aa022c07105fa011402d8fc7005a12fc3de822b1bd5016e2ec85210582022402d8fc2814742bc80d8fbb0bb214842a081ef278e53da045d00920aa3e74044c1ef277501ae80f90c5215214840228fbf2b5e022c016949903be53dc03992cf276d01760588ee91dda3b9477885210bb23b3402d873f1db5016e2a0885d10ca217c3f2880f22d61a6c20d83ea80070154010835300063bc47748ef31d9a3b8c2ec80a2804f166c3a2873e802f491c7e3400380f6015406180c100b6017401083530162000c06a80df0111000e6e182230162000c035807300de))))) (q (q (q (ReplayFast.packedGroup 6 0x34c17382e90f9e1f4c3b7875d0f9204cc03f8a8b036e2a6422980bb23262a5c54780d308a6240c5e78d4913b20c6c5518a9b07da11aa05dc08d12ea0f7c1e98a8f152e2f3c0f88aa280ff04cc046897503420ba43e987c901a6115c0e589d900fe142418d8a8f093e0fb465e8a9b08d62a8a03fc0d3026602344ba81a105d21f3442987d30efa1f2c16b8a9902a201fc24695d680ff04140e589d901a6115c3e4877d0cb62384472808d12ea02ec03f8081151e32f455185090e2e127c54d812d1a3611ac34f8dfd125e4ca407383ef1142226431041cb81a622f454740bb81a6115c0468975017631344ec41519532041426280d308ae02344ba81a1189a14244ec848d02a21d2c0968a9b093e2a3a099ca9d0266078454c4133826629dc0468975153a18cc54581a101a6238c3258455039649f40f48a9717620cec0c591ad153e08a455187250bea558405485591c0508a62478a8f22da2a6a0f4c723011a25244ba41cb81a602344ba83e107ae2a7c54b85c108790636069808d12ea0f841eb8a9f12762a5a099c08d12ea2a743198a8b03420ba43e988030efa1f3c3da813314fe06340e582d31545072e04689750c662a2c06981e11532115432581a105d21f4c40187cf0ede1a8454781cb253e515454f86111b21072e0468975034212342478a9b039603f44e780e5023907860828441295d072e96080d3011a25d44718455137257645d88bff06522a5c1d7837f0771063653f824905ce034c046897511c627640e580eb168635f454c8a9b091a192c16a86ab0e4a578405486110c4e18ac28e825304522a5c53e8a9f1a820ca42454133953a02344ba81a105d21f4c3be87cf0ede0af44ec82bf11e62a8a084c5850c8e339a069c133031a04cc2e881e1154202344ba81a70e3a034c54e873305de1f3c3e9876f0eba50fc54c80f308a22a5cb0c9219012a12344ec80b5151e2f3c24f8aa302122a6a069c8ed15421c740468975034e04cc0f0913f286a00a491094af07961f4c1eb8a99091a05c4072875d152e02d419d814d235a034c4ec4133953e04cc54e808d12ea23b426f884510d2210c44183e1154228742b481e90dce30e2099caa103c202344ba8133152e03cc54c8cc1143904ce0468975154204cc50e4191834e064214ac221153d07c65418a9f25d235244ec8a9b1072124c08441e180ce0236111829505da086454f81a3251e1c843e787d30ede1e644418847011a29dc0018a8b0ad607c40b381f5153a2a6418e8b7b07962a841288512811b0a54173822304320bb454f928f0f9e220c3908321153a0c740f08aa10ad257c4336808d153218f453e832515161144a6581ff290631d2192c219052a0b9c11182ed153e4a3c3e7888303c22a842b487212be22a641908a9d063a023453e81150cda18f41cd81d3001a0a220f0c21906422a7418e829504460bb454f928f0f9e1dbc0d194c315160e6c09282dd03a603f40f08a7c863b086421d831d03622a8218ec219089a0c72190c2950446086454f928f0fa6211c0f8831d80062a2a021c04316690c5e1a28a0c85db086450e42db834604140b384450ed61dbc40e87cf2bca107a14cc2d913e50a5610f8219150508e699d8c16843b1c7440a821c833b1a2c2f2868b0e4e06720f1c52d25164512031c06309561ca49c784e680c70b3c95588b309564bac39486d900c6182c0f18239197a13ac273829908a20a9c1a48a228473078c255806325d6489411c82db052a1ca433542dba5d612ac39486d90c1612bc35688c725560a6415382db12c225e44ed8abf155a2a9456d8b25098601d408187d302ee02540498abb080229d2153cadf054e04441258350854f093446841e3895e01a2031c1e309561ca403188b311ce152c975922509ce13b40bd8d8883c712ac3948063255622cc4738d3f244a1b6497595b9054e139c1b681e30aad0a9e25587290db256e497584af0d5a018c95588b311ce14f434e8d3f118e08e435d896100d2459c55e8b3f13d6248c5918b95124a005407582ff02220bb41538dcf11f617c4291832083c7078c11242a582560a9211cc353064a018e25592eb0e524aac28385370a720c5c36c834d2b72018c00682cf0db21ab41208239044a13241008dcf0695018e18b842d095614e4912831d062e4aac031889a85db2cfc5c882ed16450d3625782cf00d10d2e7e3905521b2478c778434995b62b4c56c8cc112fd011e02394d0867f011c27e4339808e0ce20dac047036909de023827684f3011c13c4055808e01520abc04702ad0cf60238d5a82b3011c0ac4333808e25ca0f5c04703d50cb60238b86861f011c4ce430d808e13ea183c047099d0c1602383bc8607011c23342ff808e104a17ec04707850bee023838085d7011c17d41d9808e07620c4c0470311060602381808153011c054409b808e026a172c20f2af10b8e6078c1d16c620e450742e184be45720cfc495033e4aa48e492c485bf00dc8ae42dd83464b7a0a4c14916f90b660758ac485a30e5c46241cb820a1c8c22081ca853714ac8d2886c84f714ac66e419d808e341a084d2b70f9a214c3e987c90efa1f2c38b819d05ae130c95c869f1a364a442358dfd114200ac17f8073237a17bc0658d5110ba45ec409941907ee0254497841702121e2439d85bb11c106462b69518831b088454141878076) (ReplayFast.packedGroup 6 0x4467b3811102ea176412a8f6482233c7c0ba85d91eca174463081771e6a3d0c78f92550fba21843ec87e5049206e40ba85d91eca0084459852b0ba20c2c2cd81111b4214d435d95b124823d6c338867d0f02082c7ae85eb066622a403341779e3e318401a88b306160b942a5929904023d0c14d81111eba04e433e802482eb3ab47b3830b1e3e05d49c081111e8505d67b381751eca00bc0bb80d50b363d0a0bbc35306aa0d847ad83991ec505d67b382970fba21840ba41699ece00e4001836f1eb6487c0b4417585823d0a0b4cead1e6a022478f411182223c7c7ac8035054e089c64d87e30fba1d5c4308da10d86077c756415783aa21ec3738272804b19c4199802481a706643e787d30ede1d7449c80d2826b1904643810303aa5282099c657150903d6690934281c756a486d40dba01e07bc83d40878092012c0ab4073816201cc04340b98a2a135a00fc3e103521c6c225926926824b64376817102d64cb200ac0150c06097415f824501b6006c120801f0e0655dc0c98288803f180c12e82bf048a007c05c824121d6466c36b80f50da61b340e1833704f218dc1239257075e19a401140b98dae1b4c09a927302ee118430181350da61b5c939817702d2070c09986cd08b2195c05c826f05460454111825d0d0e185c11a86e10356038c0ba840882ef000c09a4175a3864a120b4c62b08c104d6301825d057e36ec122413384ba0afc9ce41178c06097431b401584ba1b5c30181c30a720afc122824101ea005400f863722be045c1d6408b8116430a093c1ab2375045e36986cd066e147473941078402238c137406f802604d2004c00900dd03b6004861a81c3002443f40dd80124c52069c00902ed02ee004878881731b4c36680a8804b14d417d8106801302e40128cc70012366c06b825f260100260698c7b1cae03b472b80b9004a331c05d800918f6501c721811722de1f7c8f940d38012395c29580bb004a331c63d802f01720c4424d87d91c52204c06e8d9b022e034a06ece5718f6002401783110fb245d40128cc70172250c15093991add034ea038e428177395c0048e4b004a331c63d80b9098613048f987df106e12640a293b8804b31ec004802f0986130472b80251c96049c18a40258012395c29580b90266390c3008c7b098e130c0128e510176383406e8e4706ca034c714899b27aa11c41ff833b1721037672b80251ca202ec70680b90266390c63d80090a56180418584c5098208fc21080e127aa100c71483ab09362f241a984e109c60cb205dcc7b001200bc1ac80ba804b02e429a81331c8631ec0048e570a56180426384c301a638a44cd93d508e2009406e83ff177a0e341518415020e06d42a48436826731ec0048d8722de1f7c8f98e56801302e40048353272e379a076ce291a16131ca0c917b10ba1ff43ca87570dd605a40ba86df0a5a53dc3f792db237900260048c7b0172379c66381330366392c0a681b7063e31ec725814d036e02e426384c3098a072c0f08a031402114407641e198f6392c0a684c501e627d20e5c14d098228320dbc0b90a72131c26184c5098206dc18c81cb140a230c50b8a1507160d0c44641cb898e13144ff80f3141106de26384c3098227a44f78d4913d906ce05c81b3272e131c26081b717d20e9405c853910ea0cec1e389571166180415141b78986131424f881101e6300a0d9c0b9031b00e48af4133859a04cc723938f017104ce21d81331c9602e429c84c70986131426080392762457cae384a709622fd46108905104d04ce0a2937f1ca206344198132831b02e43f2879d017e3832004cc7b017200248b98de68013383405c8de724a24dfc728879d0fd61fa48b788370fee0e1471483a51c96099c00481450265002601d80b9098600241708e43280a366a099c4c30982126208bc5fb019e0fea05ccc7b1cba395c05c8e4b1a5a20dc43193ef1add02e672e8e571a1604cc6f3802f0a5246e43f18795022e38a40c68e4324a6093405c4133831a390c0508e291a16131ca0c87fd0f2a1d5c0c68e43005a508c9298d390266331a0c6cd571c960fcc40d87951a16508c9298a63198d05460798bba826709240a28008817702ec1884117822e31ea093c7df029a177208bcde70a5e034e1c287f3268d02ee3a4879c81732da46cd408f840e21ea039c07100e60e4a040c989130e271c4e084952a6101fe046897501022a7403f83dd031a2a2a03fc08d00ce020454e80d300fe2a0c04689750342023c21d8455153202e426c8613108502e608b82c713b1023e05d89d901022a7405c807f150602344ba81a101a604cc26e88430ede023c149829114ee29f40758126811f02344ba81a101022a7405c813309ba21143ad80bb13b2034c03f8a830e624304220822115322a7c04f92e70ab2464c04789b306e621dc54b4133817627640408a9d00fe2a0c08bc49505922a8a05dc07f058e2a0a05cc0d311c61c7c38a8a9f02122a8a040c07f1506020405d80d3017202344ba81a1012a2a2c1958117153102ee40580d28173034c046897507a6202c545408180fe2a0c0d980d30e6202344ba8a9710162a2c54792eb1a922a8c8c592871536114c4ec8a99036e1dac3b888290eb621a4235929107e2287404083df05290206046897511c24b9c05c80910102088415885df153d01fe04689750342)) (q (ReplayFast.packedGroup 6 0x251c0b58d4681e7068c94787d30eba38c45d680f3177633040828bc3038a15444f940ed82662d240768a4a826704cc10f89a2826708840a84083958a0b0c5628083000605dc167813282ef2d240d18bbf227e1f4c3ae816f108e1c8c26e92211bde24ec64f4133859a10a2041ca4b1692020c4d180ed8446530c10c808d17822f0c6e48721251e1f3c3e5888303f257c45818bbb2996045432b94831509020e5a481a3158a24ac0588083044a04cc5e180ed0fa601d2099c73308ae161419a85e9051e29c2076cb49149602c404182250ee603b45d6807f03462f0c03a943f0f962eec3d294df1b9a57d40bd81d302662c0a076c1a3127603cc5e1943f1775020e52581a3158a086c5e0928f0f9e1f4c3e587cd0f321df43ae88531c622eb4079933701062eec19482d51785020e22b82cf0e5e575c2a8848d13e6196c39082d7178a0ae4594850b1aca48cc9ba808301da07d20bac201011a2d240d18bbf227e1f4c3ae816f1276577c5e184a31775054640580b11782292c5e18243198205420b7c9a3175a36648c9415b88a61422028c1e500a2078202ac021074e05041b9837b00aa475c0108225266e15640ad8a67149225b4a2d8a3282b7063c0a0837306f601548eb8021044a4cdc0ad81d324c201341728d3100be05bc1cf839d0c861acc39781ea82df05041b9837b00aa475c0108225266e26dc2ac816f02ee06640ba820d111607ca0b7c14106f601548eb85511b89056e0c7814106f60dcc02a819702b627cc0118551243205bc19884f50cd1065e0a0837306f601548eb8021044a4cdc6fb839f042a1214321415b831e05041bd805523ae0084112837306a626dc0a2820102b60924120415b82b601da0c7c14106f6070402ac0211bde0b84101853500be012c026804904620154342861680ab22cc32194f5031e065c146800d04f20bdc02a423185c2017c025820306820d6c11886852bb22c24011423185c2017c0248021074e36ec101853506820d6c45983310c8604e464f94f50d16377c31882310a8e09bc1cf82770b464f84889420384060b84087805e8407064c11f82e106820084101822500420bb402f8dbb074e013410a87030466169c28394d884070084170834105da080c1d9823f04d20bd4179833d05660e8412142b3856609a4a6d83030a0e08ca176c18502fa0c32101c23f05c20d6c010820305da08fc1618b4704d2089c15c82cd059e2c9c4f9850b17710bb611f82e106b60084146842b05f22ed45d989a116024d245db423f85c20d6c010823f05da2eb417cd33710990bb60108559177e2f044d181a9812a16d40d4423f804224a411f42e1832605d6010806706a600dc4db808921323efc9c080eb02e90b6607488a11aa10b560d1844f00e90b2e1a980670563054ca7142ab893e139a151c03727a6017a068c35d01a10a760c990dc838f071c14dc69714d10a5e1db855c803b0c6400e8bfe852b1354011409b8136228a149cb49178650d45df40d781ae4cca142c1a509b647246be427b9fda3184878427985f20032139d2b729364a42137c29d0045063e321818e840f22cc2bd842500f1071e8fe8022803f15a400f4097830a025a00ec64f0039006e0e382068023006c008425f888e184a03cc8b300f1058e1ae81628217149408542578346153212ac09517d506ce26682810365043e19f813e802f005c7e44047808e043c0d68306848f091c1118b7707b62f02123cb7707ba268a122c0632a8107660ec805e81db1844389855901da18f4348424193e601a412040ad83a602b20a4ca4b26fe091439981490bd24a54abc95ae848b0914111823526fe00e42e582468293172c4db8ca3048a08d40a48733231605ec01184370cd105261118148848b088c24b41498072052424b8039046a0914123cca3048d094e85786652165091e45983a70cde452c0114245807208d44d4805f0096012401187752295080e99b820284830b640444235846a0ddc4db8229848214e41148234848308d44db83770d2d08d62e58234847f4dcc5624235a74a0c7c34b4229901a13e210ec57b1a2100d610e8035005a3bda10ec4231f9d02ae45980aa842701a416988de801f022400780311d79082e1f48000840f349c75f802b1e4107c631e8ca30ab208720f4c46100450786a41854f079905260a48483044620d20efc4f110bd072e01c805e8387013402f41c1a3ae003204cc38d013106e61658830810f021c02f401584ba180c00a863880bf017c03241b788c24c74011414b80d2354c044411b8046552c51f83672141008e7e1802321a2149c86090531dda00b486985d90b360b042c3810b10ca387484e8755009a00e44cf80448047008c9bf909c8047008c2e890d31dda00bc19190528047430401195b1215a0d54869852b1f8649543ec87e30fba1f943ab8861036e085c94c902302363bb40a59052836f008cad88021044a080486090ad06aa434c776827b20a5056e630904b2146478c771415582aa3ee47e08fab18da0c4a0aad1a918c21e2c83989f72135026e0aa815b013506d606b8257266506ce05482ab05fd0586a7b92cb02c106a60d481c082ef0eac4f941759dd24144863909900e20a120b4c41d0e7d0446296821281133d7c7568f1f02ea3d947b381111eb200e44068f5b01123cd4026816900c905d6088937f1eb1) (q (ReplayFast.packedGroup 6 0x4ac152869d0dc602a42e6807f0126002202ec02b01020172047c2c9166d017602e80eb1c720222040c3e10e3e196c24a92a9108620fc420884b0ede1efc8e388530102023c09586a10eee48cc5d4819f26d622848fa88ef155203a4073938501c221cc0488396811f2aac57380eb01f10206954883f0f7e0a445ce91af0876089c9b58e79155500a602182c700ae00ac4e089650e3e00a44e38495058623e44bf808f137a0ad44c48081050a0a4421d8b9c811f125438f8441050a0ad44c44029858e0b3c04782910051023e71c8028808f027c3748e388087010c3989287003d010e161804327ea202c4f540438056010c023808f0e2623e40d080eb1446202c55e95d50129023e50980eb15b9020e6fc876b0f4a1edc0ab80948057023c0158083299e011e0348046812b085c03f4043a5d6007a015c04300560b0c5b1408f858e020e0418b62811b577c03f40838056010e021801e80df01a4a678088808f0bc40444043843e2d8c0378c1d255630543918047181e0b3c1698a0f299e0afc248804280df01bc21d8b630e2e011c60781a301620bbc3e987cd0efa1f244298083141e571c04a806e81071a7c38b81a3025a124c139883901060b640a7406f808e303c34f8b630e2e1aec0d180b105de1f4c3e687c910a601bc1668a0f05c6124c139808305b20482037cb630e2e068c17787cd10a61f2c3df87d30efa011c6078ad9117e283c1e580e5057a2cd4990885726a22c4c1138d1928ae123460a92731032273c37995b4808f011c5078b63015a30740378ad9011e068c0468c71256e127c6a492730fa61f2c5f586f3013a029c99e810316260ae459a86a1051a0372056c06f059e2b62037c08f008e283c5b1806f183a4aac60a8723296d023e21d8095093e03ba037c6bb008e283c075824900d202246388e8f053d011e5b188b3035a22ac09b84a705a60b340728c1d00de4cfc3e7876f015a30546b0808f180e011c5f540ad894e22ac93986f122e2061c9c8408fa85a023a04acc150892023e0018b948057007c4e181a705ce00ac60a808f227e1f4c3ae80ed01fe52bc4e1802b011e069c60a913f0fa61d7407682e7022500ae173802b141e025405680d30eb61f4495b402b9386069c2578c1d0e2e0bbc3e787d30ede1d74ae3843b024a05c405a89c3015a283c063802b17d5031e0d384af183a1c5c17787cf0ede39fc5ca8551003e306cae3943f08a2301a015c1a7141e12bc60e871705de1f2c3df87d30f921f3c3b7801f141e12bc60e81af12960af42568d49166a2ce427483ad181e10ec1bf813108de4a749b48e910246033c080802b05a102b64e181a705ce007c0698717256e1f4c3e687c910a602b45f58d49181e09cc249869f11b2020a056d2b705ae251c07e8103020a2c4c6038657018d02564e181a7012a1d6c3e882e8812b270c04a814505ce093c0b8801f015a2f3c21d8e90812b305404787230b5a05c40498095295e01fc0798bea81a7270c5b1801f183a069c16b8245182a023c89f87d30eba03b408480b301a6044e0828c072bbe0892084d43b01ff0894079d5df297d03b64e18beb0a22464a063c8b31cfe2e54228843507da22ec607849f07fa0eb41d8839117fd02b65b182e3049e352412a40a782560ae459a408f982a18cc5ca408384e611ac23292b880eb3c947588f752a8e3d1202bc199045500a603488f90111007e00f8b7700522d2402b808308761a6404780750362268c11283d3175a09fcb0b408f80522d2452581a3003e2ddc047807f011a086c4d18bc10e4216441cd80ad1759023e00f8b7701061a6421d80291692292c0d1892b018e2f0411189a3012620bc6b186a3178a338c5814083811e020c0148b49043608645e089a30e4203fc0b895e8811f020c00f80291692068c5bb807f011e059c0538bba818f15ac45640a78106007c0148b4900ae029c1118b7b17822f0c6e48474814f007c033408f8ee21dbc3ad87cf105e4a3c15d89a28107007c0148b491496015c5bb807500fe020c4d1822507a61ccc5d685c1011e2c0c0638bbb08860b6c5e18329066e581c8d683c7014e2722063ca4b003e2ddc0148b4900ea01fc04189a3011e2c0c11283d3175a170402b87330126068c4968657015203b417783cb0b5a1f3c3e5802b0ede1e643d295e7018e04040798bc30ada0644a9f81f50dce508c0e6820881e704540ad8453097211cc6de40ed92561c7438b8bc3178a056c22983051525023e081938b03aa1b6c36e808e810701d403f801f00522d2452581a316ee088c5e0928f07361f3c0e981d50ede2c0c0b38bbb001a52aa03ac01f16ee086c10c857880af2efc02b8247287500a610f89a3042e01fc00f8b7704422f0452581a12baa1c4c1648bc4803f292c03a8bbf034a00a404189a30442085c5e08def00fe1c7c00f87f919962f0c58181131775020e10f80298006020c03a8bbf169244fc3e9875d034a09244d18177091a05bc0148bc11bde04ec12b8293123e039414c89cf176100a603a8bbf034a292c0418b49227e1f4c3ae816f049205d449d807f17860a7c014813504822eec58182bd055d01d65258083049204cc5a481a301da268c0798bc102122f0c14f807504821f3c3e684af257a05cc4418853178a123421d920482130b5c495845712761544aeb8109175a27cc2468bc5256e) (ReplayFast.packedGroup 6 0x274717940d054e098a01ac1bb001e088c0148d9d0442282c1d3817906f6086c1698ca306ee10ec1a982cd057a0a8c00d8065127a17a4078870f05d21f3c3e987cb199e3a4412f88470f7e0ea407e816b006a0a1c157822726d22caa032c5d105ca544c52f8e252b12035201acbdd177254044d7400f837600d411183a700ca505c1a085852c32008c04a800f073a11c4040400f80ca16042bd8223074e00d44598095119e0bac1a0837f00461ccc90c8585282e15646dd800f04422f3c15592170746249c2c9853b03ee09f446d80890ba2006c6c787cf0fa61e643e481f5058a07c461682510516428a04ac00f0756007a032c7330bd216f411183a7006a003c6f9801e801f1ccc111814925d206ec1bb836f06f2586465185e90b560e9417280c90046485c13e8089001e38941a985d100ee5624145824904a247bc07140358e6646741bd837309de05f48d64013816e00d4033804d00ca004c0609577043215841e691bb041614346f9403580ce163c0668035012a046c520409594ce10ec22e94ab14d21c641138a4100fa03ec517403584d200d41538a1f214100d613482a7143e0a9c9c08fc68053088c9fa80350052029c9bf8c61010500d6014937f010600248ea803506261f7443085d1012a44cc39f906a812b00a49bf80830012475401a83130fba218404f80a70ba209441268095018a00dc6f240c58ba23ddc39f8f44813f00a49bf803501061744863809f01a9029e014937f010600248ea85d1016a3fb436287dd10c21cfc7d04029837a00a410d85d1016a0314016802f1fd63e8404880a6818b031404880c71f4241a483385270cc631042c340c7814e3fac0e8912e814f029c7f683090a7a150494b8f8e814f149c9bb878f0f1a21848b5873f27d2146405340c5aafa0c4c3ee886120a21cfc86340bda47a3e8205bc07300cd02d60c98ee8810f00dc04340b188b60a52056c5310371014699b8050813b0c3c0ac84b680eb00e40ec4073815a008404e8083012200ec05880731e163fb48978f7713e2149c0a6880122560e9488b4073815a008404e8083012202c403a83a500e63c247f586a9222901ce00180bd000602dc04e80910076020c28086630f261d540568075074a01ca03ac021013a024401d80b1016a01d47838fe92a8e419203ac00300ea02f62168fbe80eb027401d8091004202c403a809d0076024401080b50122000c01d85010cc61e4c3aa80b1111e02de2168ee8816b02c47848feb225220ac7ba40ad813a024404180030446086410f842d1436299c51982350b6e068c3a38dac813b00841858003013a10b4ad7817f0ac20b2c0588ee917c2414204ecce101623b047f6809d1f41029e8859483207502760388c2480b30b2c02c8223019a28f2034c069062e022201ec03d0f5e562a03ec5670ad629a2035c6bf04f900ee11b809101064dfc035843b007601f481c903d0cca064c14d407d813a01f4332803b0876064c9bf829a80fb00ec21d937f0326155401d809d1fde3c3403e835f101a443204ed37f225e00ec8988feb0a6203948338f090b3600b4a7b878b0f261e3c8ba875510c24e6491e93ef040a1cfc02281e3273645840cd877b246500ee13385750a7200ec21d80691cfa084c2d7847d212a08b401e406b810601ac0c9809d023e432204ec3770326008a035c0830122027413080a700d601a2053c1b504c215d43088fe7224a1f84926911f22421b0c1e0802d1e090276041809d04b6035a04ec0830122027483b861126fe04342ba81bf0be2407c7df8ee9218a42fc2a08531005a0c040e7878b0f0e431c04fc59b20a1027604180911f7e02740168ee8813b41dc04e85f1049214c40e7878f10c24dfcadf901f218a431c2a08785216a0e9486193ef20a102761bb8022812b422c13290448123020c9bf808f032656ba047c0390385023601b805e8107020c006909881070bc484c40258f66459a00ac037027e017a004c0150012320c01280090271006600c801300bd020629d8668804b179c2f282fb001214d4318801580120b3c0ce400984fe005410f8008802b037c338894d0a6a0204012801512b638241444025820e083c1a74015810201542be80250ce2253429a80830632005407b40838afa0eac012c20111c619c433e894d0a6a0094199820f018902060a082190ce219f429a83a726fe56c402a9261266e085c02983ab03020ccc1088e77190219c42c2857d116614d41128081042a14d437e81070c0618a44ae40818c4e041c0c4405d8a2a0e342ea40578da218d2023c11720ed010e016881e80530d4c0dd4009858600a402182c7005600240238057141237a40828d7309bd015e02182c700ae00a40048047005601a402e80eb15a6110426f83e1229e025202ec02b07c21c7c0448291123a2c3c530815d0129011e034804680130b1c034802900860024023ca0d15ae03ac04480eb052229945888103010500260148043058e015c15a802b07c21c7c034800913c20b24509804713d64d7422492b1108620fc42289df0fe21efc3ad8291126a46bc194822706d60da49b4856502da04bc02d80b6808f00ac1f0871f01021d744378047035246c402e404788aa1cc42ac8046810302f48c9809300bb02344ff40098056192c398808100ba0a445ce8935235e10ec22a815f044e137c41f87bf011e)))) (q (q (ReplayFast.packedGroup 6 0x26c0449423049601ec06d8539000900ee011937f00763bc42968042807717641b381df268500c60358091008e00ec85a85991f7e4dfc8628dbf00460224018804f0cc61e2c03f865b0cca19842aa808b217e4e5c1a9836f215201a41a3408b83ae1aec0f14069902600c42cc80cb081e0fd403481e280ff4dfc8628fbf011200c4331878d22d6148401181c9101a42a2027cfbf022202d2023d37f218a14847df809100d6008c01c804f219239c401d808901160594023878d22d64dfc86281c9017e42a2023c0890a723efc32d8047022e1912023c65b0a721d94023404fa18a3efc04880230cca013c86186c3007618447df808926e604a2027c091014242fc027803b011101ee9bf90db01ea20348594075a03a3ef40f790b8807b00f4035c377002500f603a90bb00724dfc011880d00f6023c0e58e250096071c738803d2bae01aa03dd37f1cd638949cb81c680eb01d4863880d26fe4364011836706fe023c03d4075a18e0dfc9bf90d900720ddc4ac880d1cd602ac8588e2501a1011691e80451cc2024c0f6819b0fa901a6388869f09261b1c44b8891110602ec2e9866680af19fc02b40618a0a145404c4051841e06ca014d14d00a1000e1b89336800301a403c8e8700ba00a42e8835300c200041248c611f923af47e380031f39000631a82971c4a2964071802f00020c8c490406980460ddc03c822104363a1c02e80290ba200540348b73000101a604b801b1b6601a403a807f14b2297c71280b3064e0c8c1364041806a01e402e82ad06fa0b9400c843b0bd21cd410d9297171214349a68041196d01e61bd85810af60174014800f26fe0dcc01a85e70bca027404f8431012a1bec1d88079096d027e00780730bce0dcc2c085e5013a160402e80290812081c04a40859d063e72030c5d12146412c52f8fb903a23b8a02ec93b00c20174b0b8db5052a01740f3800c80bb06f403080852c32160449d85c1014a1354440893105fa027c02e8c9e814b018401140858b8224ec030858106e632e42f3800f00e60a54413809d133101861bd85c1002201840f396171946170471d80a512760d4c22d80d9067632e4006803518d20ec421489f3011203ac04240a58b820044046405d9166017200ec8b30039027e459821c813322cc04c409d916602e2000c001047101860008060812f00040bc40958002366203ec0010b4901d6000823a80e700046dd406f80021442036c001122101a60008a4280cf22cc337405f80021f1202cc0010449013e12880ac806f10ec0a5922100d100967dc82512149008685c85d92175004e0008066800700bc0014005822e185ca9040038b36042a000c2230042000c02c8153004a000400282b1009e158402f803700de004c03694ab08ba046a037c72f150d01b60128021000a0ac4001926502a6088c062811b14ce29a421d807d145a23c45194005804a000c932821902a60164010822300de299c518872103460bbc3e7876f000a2e24515810305ba047421d80e50d2e004c05b400580020094001815300b20084111807300da013c2b0805f295600dc25a8005002501be037807380062dda037c153004a031410c806d17120332036c0250432000c0a980590042088c03687030aee55e444d8037002501b600080250006054c02c802104460fa40028013046e52ac22e80ae800b244c0364001843201cc000823d004a000c0a980590042001434b80a70045001603980250006054c02c8021044600142bb820b018a39ea012c00302a6030c02c80730042203403a8183004a082c381857715fe07a2012c09500de0e9406180750006203401c805f003203bc70884ed004a1bcc1f4803922ce1174282948908fe0e8a037c095018601d400181530072017c4ac801900b201cc1118907075a0004256849f002a050c1548269054e01bc0448e8d07a22b3204ac00325f1016600180950432027c0a9807304460164339867f013a025c51e823d0149025e0019265043210ec0108223018a0b2c5bf8b3b251e068c3e7876f25260b740928b7915ea03f49a6833903b6025a04ec09500b219fc33980190006086404f815300e6027419980c1018a03340269577047a37cc10540c58ac20332060c003013e008452082b10ac202961118a6702a6027c03980a50bb2428ca328fc880b3054c001809f0432088c02c823d019a299c520807d014b054c010809f214203346708fc680b300640019265012a10ec04f81530c2201cc01082230002029451e805916fe2e046ea8b3a814b37cc95593fc812b027c0a98073000600841118095000207f40d880ef26c208643798959023602bc0ff80a5016e127c6418c4b29dd02de5448747204902be03980010362008c0018d36812b086411e809f02a6008408d8094814f0334ab1409f80064e5a04ed3970755025600180cd14810096061803900be000c4ac87030dea13b48c5916908ba127c0129488810317645a24035806a06ec166800f04460b4c03289290c6a36ec10d802309aa121c0ff87b1054d01962c281dc806b06ec166800f044622cc21d837b06e2328c11082d31b760e9c01a85c112760f3465c84d3030a05f401b8307091a18d406c8e2f0f3e0a9c7364035844606ec1d3837b043602bc1698ca300520dc41bb82cd001e22cc01a8e7707620eac49485050a2a16f446f83911be2) (ReplayFast.packedGroup 5 0x7c1d8808700360dec62283ab00e600640c9835300a6003c22b845109c212ac6f98e67032a02a49fe826b05020a9c0aa400786a6001c1bb837b188a007c1d880870036064c52f83130fba21843f1875701122964ad78e25010a0b049cd8fc701d63182003c377032600441bd8006802f043c046400786a6001c9bc8016803b112c24e401584020032000c001005500460008a66801f0004037400d80b2000600a81bd00260004008813d061638ec2e186bb06a6174400e83130fc61f743ca8861004213cc712400184420034007800d004a00d400f80130762123401680b100820002016c013002a00d40328335006d00961858015001a004200ac221001a009400f801307620eac2c2803500ba003c01684a5002a0064002808900120e8c0198593005d00d60de8034804b0c2c00240218ba20094a0880208063154c94b402f8ba200140448c7f1f9230b486e402d836e01e40584025a1424de47e340219f92007448784f701a900760178b04800b00140088021001200942e88035003900961a08023010642948518fb900aa0ec40438089004a028c036909b059a0b3c32a401d9dc6428c7dc8009003a00b4197904a804300440028009001e01547dc8ee302820dec85191d72b8e0164100904b23c600761248275004a0b7c0444011800a004c003c0111f72020c0038751214642842ec8ee3005a00844f9904b003a427c0a6823701110086771814502d2412a003c0832142428c1a98fb914be001a008d0a30022297c77183b1209600767dc802d010642842ec83530ea20994197885d10be09248ba916b247a080494b82370a7a02242b78d350049004685090a31f720d4c041800782c23b8a002c03d00d600c4003865b000a203401180390026023c0e5801900e6012c02480110042475c02c93370b8e00741d182ab0dea0852010c4d50eea01ba008d37f00410016406865b00464dfc008808f000a00860078ca3007500160e5890700de004c1a98539101a008c9bf818d00c6359c13e8077000a01d2008c02326fe18fc1298bd3023209641da83c522ca01ea003c023007a4dfc003880d002200847de90b9214e14b41b3853f0ade2164430873f209d0046008937f19464fb400780230077203401c801900ce1352008c03926fe0044037804300f90076abf9513028e475c02c4011901a4cdc02c91d700464dfc00981cb003200ec0258011071a007462384d480871a5c738850880774dfc114805e800f008c9bf85990076005c7e38521101a0d9c1bf8da71f7614fc0b1856f0fea21541c387e5000e212201dc03b000b14b49bf808f039601cc740804b00920f1401693af0492)) (q (ReplayFast.packedGroup 4 0x1764001800b03de0014001835324aa1f8c3ab87d922ea414402280b48017001401380039d7a001400b800301123f247ce800781d609c2001c003000a005c044803306a63f2429583130fbe20dc011800b1f96001c7e286f70d86007491d4007800a01cc01180890a5600cc18987d910261f7c4288fcb001e3f048bd87e3001a00444cc8007081100467e08fcb19e2022430683fd04d23eac01f8ad4801b00347e0400f8b72111c302400b800600141858073002e022401983531f9214ac18987d9102645ec3d6802300123f1c005800f1f8200447d59395045e111c13583bf1f7e02047c4401184ba51b415091b51f39003e4cd80071895002e0448fc90a563f1437b89550016016a006c4051cce001e23183891f79000e003804d06ee007c1d8808700360dec622807303260d4c007808306261f648ba80030032003400881e4803302d41008019049219149b9805700a10066041827b18c202f2008c01f00320ddc029804d07620eac0c98371042e049c39b87311c5d000e1bb800705ca013400f83b1075601cc0c983710005003e00382e5009a0ddc00f83b1075601cc0c98371001e000e0308003071600a41e6800d252e00c433c818b0a06143c2058283056e0044010873101b100860d58b0d08d9004627082c30365003e00382e506ee) (q (ReplayFast.packedGroup 2 0x41a98003002e3bcc044800524aa1f8c3ca87d922ea508c6309057053a09244b8807100120a8415a801503f500061a98005000649543f18795002e0224000942318c209240038ef121b63a8c82a91b505420026039946c800f000c1a9800518c2005c04492550fc61e54a1180091dea001c82c40018002) (ReplayFast.packedGroup 0 0x1930026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34048 : (runProg 6 (evenMask 217) (s34048,get4 s34048 0) p34048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h68 h76 h84 h86 h88 h94 h104 h106
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R (R Z7290 u82 82) u118 118),(R u1 Z3 1)⟩,⟨Z1129,Z5166,Z1129,Z1129⟩,⟨Z2125,Z5836,Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z6564 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z3859,Z7594,Z258⟩,⟨Z1382,(R Z5455 u38 38),Z1382,Z1382⟩,⟨Z2340,(R Z6079 u70 70),Z2340,Z2340⟩,⟨Z3110,(R Z6682 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4454,(R Z7766 u118 118),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5617 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6199 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R Z7004 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4822,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z5759 u38 38),Z1885,Z1885⟩,⟨Z2685,(R (R Z6342 u85 85) u118 118),Z2685,Z2685⟩,⟨Z3460,Z7171,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7337 u28 28),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5227 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2217,Z5853,Z2217,Z2217⟩,⟨(R Z2989 u42 42),(R Z6595 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R Z7649 u28 28),(R u79 Z331 79)⟩,⟨Z1447,(R (R Z5492 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2377,(R Z6103 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3128 63),(R Z6710 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u28 28),Z4550,(R Z7823 u104 104),(R (R u12 Z588 12) u28 28)⟩,⟨(R Z1760 u106 106),(R (R Z5656 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2542 49),(R Z6224 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R Z7043 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4868 u38 38),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1922,Z5779,Z1922,Z1922⟩,⟨(R u113 Z2738 113),Z6430,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R Z7390 u118 118),(R u1 Z101 1)⟩,⟨Z1283,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1283,Z1283⟩,⟨(R u12 Z2249 12),Z5915,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4166,(R (R Z7668 u28 28) u104 104),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u94 Z1536 94),Z5548,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6139,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3189,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4654 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z5713,Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z7069 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4885 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R (R Z5799 u38 38) u42 42) u106 106),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z6466 u28 28) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R (R Z7232 u28 28) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3813,(R Z7463 u85 85),(R (R u68 Z189 68) u76 76)⟩,⟨(R u94 Z1326 94),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6050 u70 70),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3079,Z6655,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4341 u42 42) u106 106),Z7736,(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5577,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,Z6167,Z2492,Z2492⟩,⟨(R u63 Z3237 63),(R Z6968 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4757,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1829,(R (R Z5734 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2656,(R (R Z6304 u28 28) u85 85),Z2656,Z2656⟩,⟨Z3405,(R Z7112 u28 28),Z3405,Z3405⟩⟩,⟨⟨Z941,(R (R Z5131 u42 42) u106 106),Z941,Z941⟩,⟨Z2050,(R Z5815 u38 38),Z2050,Z2050⟩,⟨(R Z2884 u24 24),Z6535,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3639,(R (R Z7263 u82 82) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R (R Z7295 u28 28) u85 85),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R Z5172 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5841 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2955 113),Z6571,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3863,(R Z7614 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,(R Z5464 u38 38),Z1392,Z1392⟩,⟨Z2345,(R Z6084 u70 70),Z2345,Z2345⟩,⟨Z3114,Z6687,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z530 15),Z4470,(R Z7779 u104 104),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5625 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R (R Z7019 u70 70) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4842 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z5764,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2695 u84 84),(R Z6348 u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3467,(R (R Z7176 u28 28) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7342 u28 28),Z35⟩,⟨Z1236,(R Z5234 u84 84),Z1236,Z1236⟩,⟨Z2229,Z5858,Z2229,Z2229⟩,⟨Z2995,(R Z6603 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3947 u42 42) u106 106),(R (R Z7653 u28 28) u104 104),(R u79 Z343 79)⟩,⟨(R u94 Z1479 94),(R (R Z5514 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2384,(R Z6110 u85 85),Z2384,Z2384⟩,⟨(R u127 Z3152 127),(R Z6885 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R (R Z4593 u38 38) u42 42) u106 106),(R Z7827 u104 104),Z618⟩,⟨Z1765,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R Z7049 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4872 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5784,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2774 u38 38),Z6439,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3542,(R (R Z7201 u82 82) u85 85),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z7422 u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R (R Z5277 u38 38) u84 84),Z1288,Z1288⟩,⟨(R u12 Z2260 12),Z5942,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u127 Z3049 127),(R Z6636 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4202 u84 84),(R (R Z7672 u28 28) u104 104),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5555 u38 38),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6144 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3201 u30 30),(R (R Z6916 u70 70) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z678,(R (R Z4662 u42 42) u106 106),Z678,Z678⟩,⟨Z1812,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2623 113),Z6276,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R Z7081 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z885 u22 22),Z4890,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2025 u104 104),(R Z5803 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6474 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3823,(R (R (R Z7472 u85 85) u104 104) u118 118),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R Z1338 u82 82),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2303,(R Z6062 u70 70),Z2303,Z2303⟩,⟨(R Z3094 u28 28),Z6663,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u12 Z470 12),Z4378,Z7743,(R u12 Z470 12)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5598,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2502 u104 104),(R (R Z6174 u82 82) u85 85),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3242 63),(R (R (R Z6975 u28 28) u70 70) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4765,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1840 u4 4),Z5738,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2665,(R Z6314 u85 85),Z2665,Z2665⟩,⟨Z3420,(R Z7130 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R Z966 u84 84),Z5149,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u38 38),(R (R Z5819 u42 42) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6544 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3645,(R (R Z7274 u82 82) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,Z7322,(R u65 Z19 65)⟩,⟨(R u88 Z1165 88),(R (R Z5176 u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2197,(R (R Z5845 u42 42) u106 106),Z2197,Z2197⟩,⟨Z2965,Z6579,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z3873,(R Z7625 u118 118),(R u15 Z305 15)⟩,⟨Z1427,(R Z5475 u38 38),Z1427,Z1427⟩,⟨Z2352,(R Z6091 u70 70),Z2352,Z2352⟩,⟨Z3118,(R Z6695 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R Z7789 u118 118),(R u79 Z555 79)⟩,⟨(R Z1735 u38 38),(R (R Z5634 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2532 113),(R Z6212 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7028 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,(R (R Z5769 u42 42) u106 106),Z1905,Z1905⟩,⟨(R Z2699 u84 84),Z6411,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3493,(R Z7182 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7361,(R u1 Z43 1)⟩,⟨Z1260,(R Z5258 u84 84),Z1260,Z1260⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R Z3012 u106 106),Z6611,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,Z4042,(R (R Z7658 u28 28) u118 118),Z353⟩,⟨(R Z1499 u85 85),Z5534,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2394,Z6120,Z2394,Z2394⟩,⟨(R u127 Z3163 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4602 u38 38),(R Z7831 u104 104),(R u15 Z634 15)⟩,⟨Z1785,(R (R Z5687 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2550 49),(R Z6234 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),(R Z7053 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4876 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5791 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6448,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3560,(R (R Z7220 u82 82) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R (R (R Z7427 u28 28) u85 85) u104 104),(R u65 Z126 65)⟩,⟨Z1308,(R (R Z5282 u38 38) u84 84),Z1308,Z1308⟩,⟨Z2273,(R Z6031 u70 70),Z2273,Z2273⟩,⟨(R u127 Z3057 127),(R Z6643 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z429,(R (R Z4218 u38 38) u84 84),(R Z7679 u28 28),Z429⟩,⟨(R u94 Z1545 94),Z5563,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2454,Z6151,Z2454,Z2454⟩,⟨Z3215,(R (R Z6925 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z695 u30 30),Z4682,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1817,(R Z5723 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6287 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R Z7100 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z889 u22 22),Z4900,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2036,(R Z5807 u38 38),Z2036,Z2036⟩,⟨Z2859,(R Z6482 u28 28),Z2859,Z2859⟩,⟨Z3617,(R Z7251 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R (R Z7481 u85 85) u118 118),(R u1 Z200 1)⟩,⟨(R Z1364 u28 28),(R Z5308 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,(R Z6067 u70 70),Z2326,Z2326⟩,⟨Z3099,Z6671,Z3099,Z3099⟩⟩,⟨⟨(R Z506 u76 76),Z4398,(R (R Z7752 u104 104) u118 118),(R Z506 u76 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5604,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2509 49),(R (R Z6185 u28 28) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R Z6979 u28 28) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4781 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u68 Z1853 68),Z5747,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,(R (R Z6324 u85 85) u104 104),Z2670,Z2670⟩,⟨Z3436,(R Z7153 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z991 u4 4) u24 24) u28 28),Z5154,(R (R (R Z991 u4 4) u24 24) u28 28),(R (R (R Z991 u4 4) u24 24) u28 28)⟩,⟨Z2096,Z5824,Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6551,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3654,(R Z7280 u82 82),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z7333 u28 28),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5187,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2209,(R (R Z5849 u42 42) u106 106),Z2209,Z2209⟩,⟨Z2978,Z6587,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z317 15),Z3879,(R (R Z7645 u28 28) u104 104),(R u15 Z317 15)⟩,⟨(R Z1443 u76 76),(R (R Z5488 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6096 u70 70) u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3122,(R Z6703 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4526 u42 42) u106 106),Z7809,(R u12 Z569 12)⟩,⟨Z1751,Z5640,Z1751,Z1751⟩,⟨(R u113 Z2537 113),(R Z6219 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4862,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1912,(R (R Z5773 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z6422 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R Z7187 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3747,(R Z7380 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1265,(R Z5264 u84 84),Z1265,Z1265⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨(R Z3016 u106 106),Z6620,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4134,(R Z7664 u28 28),(R (R Z376 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5542 u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2398,Z6131,Z2398,Z2398⟩,⟨Z3175,(R (R Z6901 u70 70) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4610 u38 38),(R Z7848 u118 118),(R u79 Z656 79)⟩,⟨Z1789,Z5699,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R Z6246 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3316,(R Z7061 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4880,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1999,(R Z5795 u38 38),Z1999,Z1999⟩,⟨(R u63 Z2820 63),(R Z6458 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R (R Z7228 u28 28) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R (R Z7433 u28 28) u85 85),(R u65 Z130 65)⟩,⟨Z1318,(R Z5286 u84 84),Z1318,Z1318⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6036 u70 70) u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3068,(R (R Z6648 u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u84 84),(R (R Z7685 u28 28) u118 118),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5569 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2476,Z6160,Z2476,Z2476⟩,⟨(R Z3224 u118 118),(R Z6931 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u94 Z707 94),Z4714,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1821,Z5729,Z1821,Z1821⟩,⟨Z2647,(R Z6298 u85 85),Z2647,Z2647⟩,⟨Z3392,(R Z7108 u28 28),Z3392,Z3392⟩⟩,⟨⟨Z926,(R (R Z5095 u42 42) u106 106),Z926,Z926⟩,⟨Z2040,(R Z5811 u38 38),Z2040,Z2040⟩,⟨Z2871,(R (R Z6487 u28 28) u118 118),Z2871,Z2871⟩,⟨Z3632,(R (R Z7255 u82 82) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3849,(R Z7573 u28 28),(R u65 Z233 65)⟩,⟨Z1371,Z5427,Z1371,Z1371⟩,⟨Z2330,(R (R Z6074 u70 70) u104 104),Z2330,Z2330⟩,⟨Z3106,Z6676,Z3106,Z3106⟩⟩,⟨⟨(R Z510 u106 106),(R Z4434 u38 38),Z7760,(R Z510 u106 106)⟩,⟨(R u88 Z1650 88),(R (R Z5610 u42 42) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2515 49),(R Z6194 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6995 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4816,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1860 68),(R Z5755 u38 38),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,(R Z6336 u85 85),Z2678,Z2678⟩,⟨Z3454,(R Z7157 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z1038,(R Z5161 u38 38),Z1038,Z1038⟩,⟨(R Z2108 u42 42),Z5832,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2930 49),Z6559,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3666,(R (R Z7285 u82 82) u118 118),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7291 u82 82),(R u1 Z4 1)⟩,⟨Z1141,Z5167,Z1141,Z1141⟩,⟨(R Z2130 u106 106),(R (R Z5838 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2947 113),Z6566,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3860,Z7596,(R Z268 u22 22)⟩,⟨Z1388,(R (R Z5457 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2341,(R Z6080 u70 70),Z2341,Z2341⟩,⟨Z3111,(R Z6683 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4458,Z7767,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5618 u38 38) u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6200 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7011 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4823,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R (R Z5761 u42 42) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2687,(R (R Z6344 u85 85) u118 118),Z2687,Z2687⟩,⟨Z3462,(R Z7172 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7338 u28 28),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2219,Z5854,Z2219,Z2219⟩,⟨(R Z2990 u42 42),(R Z6596 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R (R Z7650 u28 28) u118 118),(R u79 Z335 79)⟩,⟨Z1464,(R (R Z5493 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2378,(R Z6104 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3138 63),(R Z6711 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u12 (R Z589 u4 4) 12) u28 28),(R (R Z4561 u42 42) u106 106),(R Z7824 u104 104),(R (R u12 (R Z589 u4 4) 12) u28 28)⟩,⟨Z1761,(R (R Z5665 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2543 49),(R (R Z6225 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R Z7044 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1923,Z5780,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6431,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R (R Z7197 u82 82) u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7397 u118 118),(R u1 Z103 1)⟩,⟨Z1285,(R Z5271 u84 84),Z1285,Z1285⟩,⟨Z2250,Z5922,Z2250,Z2250⟩,⟨(R u63 Z3037 63),(R Z6631 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4174,(R (R Z7669 u28 28) u104 104),(R u88 (R u68 Z396 68) 88)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5551 u38 38),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,(R (R Z6912 u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z669,(R (R Z4657 u42 42) u106 106),Z669,Z669⟩,⟨Z1800,Z5714,Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R Z6268 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R (R Z7070 u28 28) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4886 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R (R (R Z5800 u38 38) u42 42) u106 106),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R (R Z6467 u28 28) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,(R (R Z7233 u28 28) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3814,(R (R Z7469 u85 85) u104 104),(R (R u68 Z190 68) u84 84)⟩,⟨(R u94 Z1327 94),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2295,(R Z6052 u70 70),Z2295,Z2295⟩,⟨Z3082,Z6656,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4342 u42 42) u106 106),Z7738,(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5581,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,Z6168,Z2493,Z2493⟩,⟨(R u63 Z3238 63),(R (R Z6972 u28 28) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4760,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1830,(R (R Z5735 u42 42) u106 106),Z1830,Z1830⟩,⟨Z2657,(R Z6310 u85 85),Z2657,Z2657⟩,⟨Z3412,(R Z7113 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z961,(R Z5139 u38 38),Z961,Z961⟩,⟨(R Z2051 u38 38),(R Z5816 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z2885 u24 24),Z6536,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3641,(R Z7264 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7297 u85 85),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R Z5173 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R (R Z5842 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z6572,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,(R (R Z7616 u104 104) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,(R (R Z5466 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2347,(R Z6087 u70 70),Z2347,Z2347⟩,⟨Z3115,Z6688,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),Z4474,(R (R Z7780 u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨(R u113 Z2529 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4850 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,Z5765,Z1899,Z1899⟩,⟨(R Z2696 u84 84),(R Z6402 u28 28),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3488,(R Z7178 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7355 u104 104),(R u1 Z40 1)⟩,⟨Z1241,(R Z5237 u84 84),Z1241,Z1241⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨Z3002,(R Z6604 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z3978,(R Z7654 u28 28),(R u79 Z344 79)⟩,⟨(R u94 Z1480 94),(R (R Z5525 u42 42) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2388,(R Z6111 u85 85),Z2388,Z2388⟩,⟨(R u127 Z3153 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4594 u38 38) u42 42) u106 106),(R (R Z7828 u104 104) u118 118),(R u15 Z621 15)⟩,⟨Z1770,(R Z5674 u38 38),Z1770,Z1770⟩,⟨(R u49 Z2547 49),(R Z6230 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z7050 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4873 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5786,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6440,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3543,(R (R Z7215 u28 28) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3764,(R (R Z7424 u28 28) u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1296,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),Z1296,Z1296⟩,⟨(R u12 Z2261 12),Z5943,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3050 127),(R Z6639 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4210 u84 84),(R Z7673 u28 28),(R u1 Z415 1)⟩,⟨(R u94 Z1542 94),(R Z5556 u38 38),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,(R Z6919 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z682,(R (R Z4663 u42 42) u106 106),Z682,Z682⟩,⟨Z1813,(R Z5719 u38 38),Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z6280,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7095 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z886 u22 22),Z4894,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5804 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6475 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3614,(R (R Z7237 u28 28) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3829,(R (R Z7473 u85 85) u104 104),Z194⟩,⟨Z1341,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1341,Z1341⟩,⟨Z2318,(R Z6063 u70 70),Z2318,Z2318⟩,⟨(R Z3095 u28 28),Z6664,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4386 u38 38),Z7747,(R u12 Z471 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5599 u38 38),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2503,(R (R Z6175 u82 82) u85 85),Z2503,Z2503⟩,⟨(R u63 Z3244 63),(R (R Z6976 u28 28) u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4774 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u4 4),Z5739,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2666,(R Z6316 u85 85),Z2666,Z2666⟩,⟨Z3432,Z7134,Z3432,Z3432⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5150 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2056 u38 38),(R (R Z5820 u42 42) u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2912,Z6546,Z2912,Z2912⟩,⟨Z3647,(R (R Z7275 u82 82) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z7328,(R u65 Z20 65)⟩,⟨Z1174,(R (R Z5177 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2203,(R (R Z5846 u42 42) u106 106),Z2203,Z2203⟩,⟨Z2966,Z6580,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3874,Z7626,(R u15 Z308 15)⟩,⟨Z1433,(R Z5477 u38 38),Z1433,Z1433⟩,⟨Z2358,(R Z6092 u70 70),Z2358,Z2358⟩,⟨Z3119,(R Z6696 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4506,(R Z7798 u104 104),(R u79 Z556 79)⟩,⟨(R Z1736 u42 42),(R (R Z5635 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),(R Z6214 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R Z7029 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4856,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1906,(R (R Z5770 u42 42) u106 106),Z1906,Z1906⟩,⟨Z2700,Z6412,Z2700,Z2700⟩,⟨Z3495,(R Z7183 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7376,(R u1 Z44 1)⟩,⟨Z1261,(R (R Z5259 u38 38) u84 84),Z1261,Z1261⟩,⟨Z2237,Z5867,Z2237,Z2237⟩,⟨Z3013,Z6612,Z3013,Z3013⟩⟩,⟨⟨Z357,Z4046,(R Z7659 u28 28),Z357⟩,⟨(R u94 Z1527 94),(R (R Z5535 u42 42) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2395 u106 106),(R Z6122 u28 28),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6898 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4605 u38 38),(R (R Z7832 u104 104) u118 118),(R u79 Z645 79)⟩,⟨Z1786,(R (R Z5689 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6236 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3298 127),Z7055,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4877,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z5792 u38 38),Z1977,Z1977⟩,⟨Z2806,(R Z6454 u28 28),Z2806,Z2806⟩,⟨Z3561,(R Z7222 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R (R Z7429 u28 28) u85 85),(R u65 Z127 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5283 u38 38) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2274,(R Z6032 u70 70),Z2274,Z2274⟩,⟨(R u127 Z3061 127),(R Z6644 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4226 u42 42) u84 84) u106 106),(R (R Z7680 u28 28) u118 118),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5566 u42 42) u106 106),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2465,Z6152,Z2465,Z2465⟩,⟨(R u94 Z3216 94),(R Z6926 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4686,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1818,(R Z5724 u38 38),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6288 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨Z917,Z4902,Z917,Z917⟩,⟨Z2037,(R Z5808 u38 38),Z2037,Z2037⟩,⟨Z2860,(R Z6483 u28 28),Z2860,Z2860⟩,⟨Z3618,(R Z7252 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3842,(R Z7568 u28 28),(R u1 Z201 1)⟩,⟨(R Z1366 u28 28),(R Z5310 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2327,(R Z6068 u70 70),Z2327,Z2327⟩,⟨Z3100,Z6672,Z3100,Z3100⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4406,(R Z7753 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5607,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2510 49),(R (R Z6186 u28 28) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z6980 u28 28) u70 70) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4782 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u68 Z1854 68),Z5749,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R Z6328 u85 85),Z2671,Z2671⟩,⟨Z3437,(R Z7154 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z5158 u38 38) u42 42) u106 106),(R (R (R Z995 u4 4) u24 24) u28 28),(R (R (R Z995 u4 4) u24 24) u28 28)⟩,⟨(R Z2104 u42 42),Z5825,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2926 49),Z6552,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3661,(R (R Z7281 u82 82) u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7334 u28 28),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5213 u38 38) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2210,(R (R Z5850 u42 42) u106 106),Z2210,Z2210⟩,⟨(R Z2986 u42 42),Z6588,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R Z7646 u28 28),(R u15 Z318 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5489 u42 42) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2372 u38 38),(R Z6098 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3123,(R Z6704 u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u12 Z578 12),Z4530,(R Z7810 u118 118),(R u12 Z578 12)⟩,⟨Z1754,Z5642,Z1754,Z1754⟩,⟨(R u113 Z2538 113),(R Z6220 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z7037 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4863,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,Z5775,Z1918,Z1918⟩,⟨(R u49 Z2707 49),(R Z6423 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3512,(R (R Z7189 u82 82) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R (R Z7381 u104 104) u118 118),(R u65 Z70 65)⟩,⟨Z1273,(R Z5265 u84 84),Z1273,Z1273⟩,⟨Z2242,Z5883,Z2242,Z2242⟩,⟨(R Z3017 u106 106),(R Z6623 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z377 u24 24),Z4138,(R (R Z7665 u28 28) u118 118),(R Z377 u24 24)⟩,⟨(R u94 Z1533 94),Z5543,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2399 u106 106),Z6132,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3177,(R (R Z6904 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4622 u42 42) u106 106),(R Z7849 u118 118),(R u79 Z657 79)⟩,⟨Z1796,(R Z5708 u38 38),Z1796,Z1796⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6248 u28 28),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4882,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,(R (R (R Z5796 u38 38) u42 42) u106 106),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z6460 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3578,(R (R Z7229 u28 28) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3799,(R (R Z7446 u85 85) u104 104),(R u68 Z174 68)⟩,⟨(R u94 Z1320 94),(R Z5288 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6038 u70 70),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3071,(R Z6650 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4246 u84 84),(R Z7686 u28 28),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5570 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R Z6162 u118 118),Z2477,Z2477⟩,⟨(R u63 Z3233 63),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4722,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1823,Z5731,Z1823,Z1823⟩,⟨Z2652,(R Z6300 u85 85),Z2652,Z2652⟩,⟨Z3395,(R Z7109 u28 28),Z3395,Z3395⟩⟩,⟨⟨Z934,Z5105,Z934,Z934⟩,⟨Z2047,(R Z5812 u38 38),Z2047,Z2047⟩,⟨Z2873,(R (R Z6488 u28 28) u118 118),Z2873,Z2873⟩,⟨Z3633,(R Z7256 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3854,(R Z7575 u28 28),(R u65 Z238 65)⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨Z2331,(R (R Z6075 u70 70) u104 104),Z2331,Z2331⟩,⟨Z3107,Z6678,Z3107,Z3107⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4438,(R Z7761 u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6195 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z6996 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4817 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1864 68),(R Z5756 u38 38),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R Z6338 u85 85),Z2679,Z2679⟩,⟨Z3455,Z7164,Z3455,Z3455⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5162 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2109,Z5833,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6560,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3668,(R Z7286 u82 82),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3688,(R (R Z7292 u82 82) u118 118),(R u1 Z7 1)⟩,⟨Z1142,Z5168,Z1142,Z1142⟩,⟨(R Z2131 u106 106),(R (R Z5839 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2952 113),Z6567,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3861,Z7604,(R Z269 u38 38)⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨Z2342,(R Z6082 u70 70),Z2342,Z2342⟩,⟨Z3112,(R Z6684 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4462,(R Z7768 u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5619 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6203 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R Z7017 u70 70) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4829 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z5762,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2690,(R Z6346 u85 85),Z2690,Z2690⟩,⟨Z3463,(R (R Z7173 u82 82) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7340 u28 28),(R u65 Z31 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5231 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R Z2991 u42 42),Z6599,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z3923,(R Z7651 u28 28),(R u79 Z340 79)⟩,⟨(R Z1470 u30 30),Z5511,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨(R u63 Z3140 63),(R Z6712 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u28 28),(R (R Z4563 u42 42) u106 106),(R (R Z7825 u104 104) u118 118),(R (R u12 (R Z590 u4 4) 12) u28 28)⟩,⟨(R Z1762 u106 106),Z5667,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4870 u38 38),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1955,Z5781,Z1955,Z1955⟩,⟨(R (R Z2750 u85 85) u118 118),Z6432,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3536,(R (R Z7199 u82 82) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7416 u85 85) u104 104),(R u1 Z104 1)⟩,⟨Z1286,(R Z5273 u84 84),Z1286,Z1286⟩,⟨(R u12 Z2251 12),Z5931,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3042,(R Z6632 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z406,Z4182,(R (R Z7670 u28 28) u104 104),Z406⟩,⟨(R u94 Z1539 94),(R (R (R Z5552 u38 38) u42 42) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6142 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3199 u30 30),(R (R Z6914 u70 70) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z671,(R (R Z4658 u42 42) u106 106),Z671,Z671⟩,⟨Z1808,Z5716,Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6270,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R (R Z7075 u85 85) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z878,(R (R Z4887 u42 42) u106 106),Z878,Z878⟩,⟨Z2019,(R (R (R Z5801 u38 38) u42 42) u106 106),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z6468 u28 28) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R (R Z7234 u28 28) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3816,(R (R Z7470 u85 85) u104 104),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1330,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1330,Z1330⟩,⟨Z2300,(R (R Z6054 u28 28) u70 70),Z2300,Z2300⟩,⟨Z3085,Z6659,Z3085,Z3085⟩⟩,⟨⟨Z459,(R (R Z4343 u42 42) u106 106),Z7740,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5583,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2496,(R Z6170 u82 82),Z2496,Z2496⟩,⟨(R u63 Z3239 63),(R (R Z6973 u28 28) u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4761 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1832,(R (R Z5736 u42 42) u106 106),Z1832,Z1832⟩,⟨Z2659,(R Z6311 u85 85),Z2659,Z2659⟩,⟨Z3417,(R Z7115 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5141 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2052 u38 38),(R (R Z5817 u42 42) u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u88 Z2892 88),Z6540,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3642,(R Z7267 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R Z7306 u85 85),(R u1 Z15 1)⟩,⟨(R u88 Z1161 88),(R (R Z5174 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R (R Z5843 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R Z6575 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,(R Z7617 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1421,Z5469,Z1421,Z1421⟩,⟨Z2348,(R Z6088 u70 70),Z2348,Z2348⟩,⟨Z3116,Z6691,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4486 u42 42) u106 106),(R Z7781 u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5629,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2530 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4851,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1900,Z5766,Z1900,Z1900⟩,⟨(R Z2697 u84 84),(R Z6404 u28 28),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3489,(R Z7179 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7357,(R u1 Z41 1)⟩,⟨Z1242,(R (R Z5238 u38 38) u84 84),Z1242,Z1242⟩,⟨Z2231,Z5860,Z2231,Z2231⟩,⟨Z3004,Z6607,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4006,(R Z7655 u28 28),(R u79 Z346 79)⟩,⟨(R u94 Z1483 94),Z5532,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2389,(R Z6112 u85 85),Z2389,Z2389⟩,⟨(R u127 Z3154 127),(R (R Z6889 u28 28) u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4595 u38 38) u42 42) u106 106),(R Z7829 u104 104),(R u15 Z622 15)⟩,⟨Z1782,(R Z5676 u38 38),Z1782,Z1782⟩,⟨(R u49 Z2548 49),(R Z6231 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4874 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z5789 u38 38) u42 42) u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6443 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3553,(R Z7217 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3765,(R (R Z7425 u28 28) u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1297,(R (R Z5279 u38 38) u84 84),Z1297,Z1297⟩,⟨(R u12 Z2262 12),Z5951,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3051 127),(R Z6640 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4211 u84 84),(R Z7675 u28 28),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5559 u42 42) u106 106),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3210 94),(R (R Z6920 u28 28) u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z689,(R (R Z4670 u42 42) u106 106),Z689,Z689⟩,⟨Z1814,(R Z5721 u38 38),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6284,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3342,Z7097,Z3342,Z3342⟩⟩,⟨⟨(R Z887 u22 22),Z4895,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5805 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6476 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3615,(R Z7248 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R Z7479 u85 85),(R u1 Z195 1)⟩,⟨Z1356,(R Z5298 u84 84),Z1356,Z1356⟩,⟨Z2319,(R Z6064 u70 70),Z2319,Z2319⟩,⟨(R Z3096 u28 28),(R Z6667 u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z484 u42 42),Z4390,(R Z7749 u104 104),(R Z484 u42 42)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5601 u42 42) u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2504 u104 104),(R (R Z6176 u82 82) u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3245 63),(R (R Z6977 u28 28) u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4775 u38 38) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1846,Z5742,Z1846,Z1846⟩,⟨Z2667,(R (R Z6322 u85 85) u104 104),Z2667,Z2667⟩,⟨Z3433,Z7136,Z3433,Z3433⟩⟩,⟨⟨Z969,Z5152,Z969,Z969⟩,⟨Z2083,(R (R Z5821 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u49 Z2914 49),Z6547,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3649,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7330 u118 118),(R u65 Z21 65)⟩,⟨(R Z1181 u85 85),Z5179,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2204,(R (R Z5847 u42 42) u106 106),Z2204,Z2204⟩,⟨Z2972,Z6583,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z309 15),Z3875,Z7631,(R u15 Z309 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5479 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2364,(R (R Z6094 u70 70) u118 118),Z2364,Z2364⟩,⟨Z3120,Z6700,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z557 79),Z4510,(R Z7800 u104 104),(R u79 Z557 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5637 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2534 113),(R Z6215 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z7031 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4859 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1907,(R (R Z5771 u42 42) u106 106),Z1907,Z1907⟩,⟨(R u49 Z2701 49),Z6416,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3496,(R Z7184 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R Z7378 u104 104),(R u1 Z45 1)⟩,⟨Z1262,(R Z5260 u84 84),Z1262,Z1262⟩,⟨Z2238,Z5869,Z2238,Z2238⟩,⟨(R Z3014 u106 106),Z6616,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4122 u84 84),(R (R Z7660 u28 28) u104 104),(R (R Z374 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5538,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2396 u106 106),(R Z6124 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4606 u38 38),(R Z7844 u118 118),(R u79 Z646 79)⟩,⟨Z1787,(R (R Z5690 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2569 113),Z6242,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R Z7056 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4878,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1978,(R Z5793 u38 38),Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z6455 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,(R Z7224 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R Z7431 u28 28) u85 85),(R u65 Z128 65)⟩,⟨(R u94 Z1315 94),(R (R Z5284 u38 38) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2276,(R (R Z6034 u70 70) u82 82),Z2276,Z2276⟩,⟨(R u127 Z3062 127),(R (R Z6646 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4230 u84 84),(R Z7681 u28 28),(R u65 Z437 65)⟩,⟨(R u94 Z1549 94),(R (R Z5567 u42 42) u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2466,Z6156,Z2466,Z2466⟩,⟨(R u94 Z3219 94),(R Z6927 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4690,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1819,(R (R Z5725 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩,⟨⟨Z922,(R (R Z5064 u38 38) u84 84),Z922,Z922⟩,⟨Z2038,(R Z5809 u38 38),Z2038,Z2038⟩,⟨Z2865,(R Z6484 u28 28),Z2865,Z2865⟩,⟨Z3619,(R Z7253 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R Z7569 u28 28),(R u1 Z206 1)⟩,⟨Z1369,Z5421,Z1369,Z1369⟩,⟨Z2328,(R Z6071 u70 70),Z2328,Z2328⟩,⟨Z3101,Z6674,Z3101,Z3101⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4422,Z7754,(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5608 u38 38),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2511 49),(R (R Z6187 u28 28) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R (R Z6981 u28 28) u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4806 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1858,(R Z5753 u38 38),Z1858,Z1858⟩,⟨Z2672,(R Z6330 u85 85),Z2672,Z2672⟩,⟨Z3439,(R Z7155 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),(R Z5159 u38 38),(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨(R Z2105 u42 42),Z5828,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2927 49),Z6555,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3663,(R Z7283 u82 82),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7335 u28 28),(R u65 Z26 65)⟩,⟨(R u88 Z1216 88),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2212,(R (R Z5851 u42 42) u106 106),Z2212,Z2212⟩,⟨Z2987,Z6591,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R Z7647 u28 28),(R u15 Z320 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5490 u42 42) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6099 u70 70),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u28 28),Z4542,Z7812,(R (R u12 (R Z586 u4 4) 12) u28 28)⟩,⟨Z1757,Z5647,Z1757,Z1757⟩,⟨(R u113 Z2540 113),(R Z6222 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4864,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,Z5776,Z1919,Z1919⟩,⟨(R u49 Z2712 49),(R Z6424 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3515,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7382 u104 104),Z88⟩,⟨Z1274,(R (R Z5268 u38 38) u84 84),Z1274,Z1274⟩,⟨Z2247,(R Z5886 u82 82),Z2247,Z2247⟩,⟨Z3018,(R Z6624 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4146,(R Z7666 u28 28),(R (R Z378 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5544 u42 42) u106 106),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2400 u106 106),Z6135,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3182,(R (R (R Z6905 u28 28) u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4649 u42 42) u106 106),(R Z7852 u118 118),(R u79 Z658 79)⟩,⟨Z1797,Z5709,Z1797,Z1797⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3318,(R Z7066 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4883 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,(R (R (R Z5797 u38 38) u42 42) u106 106),Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6464 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3579,(R (R Z7230 u28 28) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3810,(R Z7448 u85 85),(R u68 Z180 68)⟩,⟨(R u94 Z1321 94),(R Z5289 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6040 u70 70),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3073,(R Z6651 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z447 65),(R Z4250 u84 84),(R (R Z7687 u28 28) u118 118),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5571 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,(R Z6163 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3234 63),(R (R Z6945 u70 70) u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,Z4726,Z710,Z710⟩,⟨Z1824,(R (R Z5732 u42 42) u106 106),Z1824,Z1824⟩,⟨Z2654,(R (R Z6301 u28 28) u85 85),Z2654,Z2654⟩,⟨Z3397,(R Z7110 u28 28),Z3397,Z3397⟩⟩,⟨⟨Z936,Z5111,Z936,Z936⟩,⟨Z2048,(R Z5813 u38 38),Z2048,Z2048⟩,⟨(R Z2881 u24 24),(R Z6490 u28 28),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R (R Z7258 u82 82) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3855,(R (R Z7576 u28 28) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1376,(R (R Z5436 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2338,(R (R Z6076 u70 70) u104 104),Z2338,Z2338⟩,⟨Z3108,Z6679,Z3108,Z3108⟩⟩,⟨⟨Z512,(R (R Z4442 u42 42) u106 106),Z7763,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5613,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2520 49),(R Z6196 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),(R Z6998 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4818,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1865 u104 104),(R Z5757 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2681,(R Z6339 u85 85),Z2681,Z2681⟩,⟨Z3456,(R Z7165 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5164 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z5834,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z6562 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3670,(R Z7287 u82 82),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7294 u85 85),(R u1 Z8 1)⟩,⟨(R Z1150 u24 24),Z5169,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5840 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2953 113),Z6568,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3862,(R Z7613 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨Z2344,(R Z6083 u70 70),Z2344,Z2344⟩,⟨Z3113,Z6686,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z525 15),Z4466,(R Z7777 u104 104),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5621 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6204 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R Z7018 u70 70) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4831 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z5763,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2694,(R Z6347 u85 85),Z2694,Z2694⟩,⟨Z3465,(R Z7175 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R (R Z7341 u28 28) u118 118),(R u65 Z34 65)⟩,⟨Z1235,(R Z5232 u84 84),Z1235,Z1235⟩,⟨Z2224,Z5857,Z2224,Z2224⟩,⟨Z2992,Z6600,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z3931,(R Z7652 u28 28),(R u79 Z341 79)⟩,⟨(R Z1471 u30 30),(R Z5512 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2383,Z6108,Z2383,Z2383⟩,⟨(R u127 Z3151 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u28 28),Z4574,(R Z7826 u104 104),(R (R u12 (R Z591 u4 4) 12) u28 28)⟩,⟨(R Z1763 u106 106),(R Z5672 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7048 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4871 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5783,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2764,Z6436,Z2764,Z2764⟩,⟨Z3539,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3762,(R Z7420 u85 85),(R Z113 u4 4)⟩,⟨Z1287,(R Z5274 u84 84),Z1287,Z1287⟩,⟨(R u12 Z2252 12),Z5935,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3045 127),(R Z6635 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4186,(R (R (R Z7671 u28 28) u104 104) u118 118),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5553 u38 38),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3200 u30 30),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z676,(R (R Z4660 u42 42) u106 106),Z676,Z676⟩,⟨Z1809,(R Z5717 u38 38),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z6272,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R Z7079 u85 85),Z3325,Z3325⟩⟩,⟨⟨Z879,(R (R Z4888 u42 42) u106 106),Z879,Z879⟩,⟨(R Z2024 u104 104),(R Z5802 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6472 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3596,(R (R Z7235 u28 28) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3817,(R (R Z7471 u85 85) u104 104),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨(R u94 Z1333 94),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2302,(R (R Z6056 u28 28) u70 70),Z2302,Z2302⟩,⟨(R Z3093 u28 28),Z6660,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u12 Z460 12),Z4370,(R Z7741 u104 104),(R u12 Z460 12)⟩,⟨Z1606,(R (R Z5591 u42 42) u106 106),Z1606,Z1606⟩,⟨(R Z2501 u104 104),(R Z6172 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3241 63),(R (R Z6974 u28 28) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4764,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1835,(R (R Z5737 u42 42) u106 106),Z1835,Z1835⟩,⟨Z2664,(R Z6312 u85 85),Z2664,Z2664⟩,⟨Z3418,(R (R Z7116 u28 28) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z965 u84 84),Z5144,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2053 u38 38),(R (R Z5818 u42 42) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u88 Z2903 88),(R Z6543 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3644,(R (R Z7273 u82 82) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R Z7320 u28 28),(R u1 Z18 1)⟩,⟨(R u88 Z1162 88),(R (R Z5175 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,(R (R Z5844 u42 42) u106 106),Z2191,Z2191⟩,⟨Z2961,(R Z6576 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z300,Z3868,Z7624,Z300⟩,⟨Z1424,(R (R (R Z5474 u38 38) u42 42) u106 106),Z1424,Z1424⟩,⟨Z2351,(R Z6090 u70 70),Z2351,Z2351⟩,⟨Z3117,Z6692,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z551 79),Z4490,Z7788,(R u79 Z551 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5632 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2531 113),(R Z6211 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7027 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4852 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R (R Z5768 u42 42) u106 106),Z1901,Z1901⟩,⟨(R Z2698 u84 84),Z6410,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3491,(R (R Z7181 u82 82) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7360 u118 118),(R u1 Z42 1)⟩,⟨Z1259,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨Z349,(R (R Z4022 u42 42) u106 106),(R Z7657 u28 28),Z349⟩,⟨Z1492,(R Z5533 u38 38),Z1492,Z1492⟩,⟨Z2390,Z6119,Z2390,Z2390⟩,⟨(R u127 Z3162 127),(R Z6891 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4596 u38 38) u42 42) u106 106),(R (R Z7830 u104 104) u118 118),(R u15 Z632 15)⟩,⟨Z1783,(R (R Z5680 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2549 49),(R Z6232 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R Z7052 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4875 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5790 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6444 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3559,(R Z7218 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3771,(R (R Z7426 u28 28) u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1298,(R (R Z5281 u38 38) u84 84),Z1298,Z1298⟩,⟨(R Z2263 u42 42),(R Z6030 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6642 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4213 u84 84),(R Z7678 u28 28),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5562,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6150,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6922 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4678,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1815,(R Z5722 u38 38),Z1815,Z1815⟩,⟨(R u113 Z2633 113),(R Z6286 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,Z7098,Z3372,Z3372⟩⟩,⟨⟨Z888,Z4898,Z888,Z888⟩,⟨Z2035,(R Z5806 u38 38),Z2035,Z2035⟩,⟨Z2855,(R Z6480 u28 28),Z2855,Z2855⟩,⟨Z3616,(R (R Z7250 u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3831,(R Z7480 u85 85),(R u1 Z199 1)⟩,⟨(R Z1362 u28 28),(R Z5307 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2321,(R Z6066 u70 70),Z2321,Z2321⟩,⟨(R Z3097 u28 28),(R Z6668 u118 118),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z502,(R (R Z4395 u42 42) u106 106),(R Z7751 u104 104),Z502⟩,⟨(R (R Z1630 u24 24) u30 30),Z5602,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2505 u104 104),(R Z6184 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3247 63),(R (R Z6978 u28 28) u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4780 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u68 Z1848 68),Z5743,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,(R (R Z6323 u85 85) u104 104),Z2668,Z2668⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩,⟨⟨Z974,Z5153,Z974,Z974⟩,⟨Z2095,Z5823,Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3651,(R (R Z7277 u82 82) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7331,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5183,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2205,(R (R Z5848 u42 42) u106 106),Z2205,Z2205⟩,⟨Z2976,Z6584,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z315 15),Z3876,(R Z7643 u28 28),(R u15 Z315 15)⟩,⟨(R Z1442 u84 84),(R (R Z5481 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6095 u70 70) u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3121,(R Z6702 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4525 u42 42) u106 106),(R (R Z7801 u104 104) u118 118),(R Z562 u76 76)⟩,⟨Z1750,Z5639,Z1750,Z1750⟩,⟨(R u113 Z2536 113),(R Z6216 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7035 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,Z4860,Z758,Z758⟩,⟨Z1911,(R (R Z5772 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2705 49),Z6420,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,(R (R Z7186 u82 82) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3746,(R Z7379 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1264,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1264,Z1264⟩,⟨Z2240,Z5870,Z2240,Z2240⟩,⟨(R Z3015 u106 106),Z6619,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4123 u84 84),(R Z7662 u28 28),(R Z375 u4 4)⟩,⟨(R u94 Z1530 94),Z5539,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2397 u106 106),Z6130,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6900 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4607 u38 38),(R Z7846 u118 118),(R u79 Z648 79)⟩,⟨Z1788,(R (R Z5692 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2570 113),Z6244,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3300 127),Z7058,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z811,Z4879,Z811,Z811⟩,⟨Z1983,(R Z5794 u38 38),Z1983,Z1983⟩,⟨(R u63 Z2815 63),(R Z6456 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R (R Z7225 u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R (R (R Z7432 u28 28) u85 85) u118 118),(R u65 Z129 65)⟩,⟨Z1317,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1317,Z1317⟩,⟨Z2285,(R (R Z6035 u70 70) u82 82),Z2285,Z2285⟩,⟨(R u127 Z3063 127),(R (R Z6647 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4234 u84 84),(R (R Z7683 u28 28) u118 118),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5568 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2469,Z6159,Z2469,Z2469⟩,⟨(R u94 Z3222 94),(R (R Z6930 u70 70) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z704,Z4694,Z704,Z704⟩,⟨Z1820,Z5728,Z1820,Z1820⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3380,(R Z7105 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z924,(R (R (R Z5066 u42 42) u84 84) u106 106),Z924,Z924⟩,⟨Z2039,(R Z5810 u38 38),Z2039,Z2039⟩,⟨Z2870,(R (R Z6486 u28 28) u118 118),Z2870,Z2870⟩,⟨Z3620,(R Z7254 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R (R Z7571 u28 28) u104 104),(R u1 Z213 1)⟩,⟨Z1370,(R (R Z5424 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2329,(R Z6072 u70 70),Z2329,Z2329⟩,⟨Z3105,Z6675,Z3105,Z3105⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4426,Z7756,(R (R Z509 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),Z5609,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),(R (R Z6188 u28 28) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4815,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u68 Z1859 68),(R (R (R Z5754 u38 38) u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,(R Z6332 u85 85),Z2673,Z2673⟩,⟨Z3452,(R (R Z7156 u104 104) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z1037,(R Z5160 u38 38),Z1037,Z1037⟩,⟨(R Z2107 u42 42),Z5829,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2929 49),Z6556,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3665,(R Z7284 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7336 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5225 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2214,(R (R Z5852 u42 42) u106 106),Z2214,Z2214⟩,⟨(R Z2988 u42 42),Z6592,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R Z7648 u28 28),(R u79 Z328 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5491 u42 42) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2376,(R Z6100 u70 70),Z2376,Z2376⟩,⟨(R u63 Z3127 63),Z6708,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z4546,(R Z7818 u104 104),(R u12 (R Z587 u4 4) 12)⟩,⟨(R Z1759 u106 106),(R Z5654 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,(R Z6223 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R Z7041 u28 28) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4865,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1920,Z5777,Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6428,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z7192 u82 82) u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7387,(R u1 Z100 1)⟩,⟨Z1282,(R Z5269 u84 84),Z1282,Z1282⟩,⟨Z2248,(R Z5906 u28 28),Z2248,Z2248⟩,⟨(R u63 Z3024 63),Z6627,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R (R Z4162 u42 42) u106 106),(R (R Z7667 u28 28) u104 104),(R (R Z379 u4 4) u24 24)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5546,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3188,(R (R Z6907 u70 70) u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4650 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R (R Z5710 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z7067,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4884 u42 42) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2003,(R (R (R Z5798 u38 38) u42 42) u106 106),Z2003,Z2003⟩,⟨(R u127 Z2837 127),(R (R Z6465 u28 28) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3811,(R Z7450 u85 85),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1324,(R Z5290 u84 84),Z1324,Z1324⟩,⟨(R Z2293 u76 76),(R (R Z6042 u70 70) u85 85),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3074,(R Z6652 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z449 65),(R Z4251 u84 84),(R Z7734 u104 104),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5573,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2479,(R Z6164 u118 118),Z2479,Z2479⟩,⟨(R u63 Z3235 63),(R Z6961 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4730,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1826,(R (R Z5733 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2655,(R (R Z6302 u28 28) u85 85),Z2655,Z2655⟩,⟨Z3399,(R (R Z7111 u28 28) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z940,(R (R Z5120 u42 42) u106 106),Z940,Z940⟩,⟨Z2049,(R Z5814 u38 38),Z2049,Z2049⟩,⟨(R Z2882 u24 24),(R Z6492 u28 28),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3637,(R Z7260 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z249,Z3858,(R Z7577 u28 28),Z249⟩,⟨Z1381,(R (R Z5447 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2339,(R Z6078 u70 70),Z2339,Z2339⟩,⟨Z3109,Z6680,Z3109,Z3109⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4446,Z7765,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5614,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),(R Z6198 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3255 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4819 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5758 u38 38),Z1871,Z1871⟩,⟨Z2684,(R Z6340 u85 85),Z2684,Z2684⟩,⟨Z3458,Z7166,Z3458,Z3458⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5165 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,Z5835,Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z6563 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3680,(R Z7289 u82 82),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34048 ok34048)
