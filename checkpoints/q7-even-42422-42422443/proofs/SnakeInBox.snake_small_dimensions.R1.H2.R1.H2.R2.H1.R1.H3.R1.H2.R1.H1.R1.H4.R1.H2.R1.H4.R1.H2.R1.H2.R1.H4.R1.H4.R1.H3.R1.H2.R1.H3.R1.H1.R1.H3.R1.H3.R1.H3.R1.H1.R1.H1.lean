import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 16375513124) (lf 57349)) (node (lf 4362346521) (lf 963856087935844376) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964805) (lf 927847081992372288) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145189) (lf 1004418178912763974) (lf 16175145189) (lf 16175145189))) (node (node (lf 40133852274697) (lf 3440993) (lf 909828284765143096) (lf 40133852274697)) (node (lf 11745452175) (lf 98966515908636) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 819744752848519196) (lf 8117513256112264724548) (lf 9731940489)) (node (lf 1098979476296319124) (lf 109963242962996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 1044940126843371540) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 93467883945996) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 864770297587499024) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 9298023799943902789678) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 891817741525762098) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 9002893894868871446548) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204359) (lf 3178813) (lf 107763280150566) (lf 1204359)) (node (lf 1368227) (lf 16912449560) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 8265105225299742343240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250187) (lf 1098989372571549770) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3539307) (lf 8707773031077955321912) (lf 5033271307)) (node (lf 63225878470707) (lf 810733700471226396) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 860285394758287372) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 7453286321284087955464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 13423370312) (lf 1062958370959065158) (lf 12013756563)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 122608834625572) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 8117450174931155845132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 7600923348458071916596) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 12819300408) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 990873288056700948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 9002893906963499352106) (lf 4630618117)) (node (lf 127005338427527) (lf 927843783054671896) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241738821) (lf 8265123247394833252438) (lf 6241738821) (lf 6241738821)) (node (lf 7584211051) (lf 15838576735) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140957195) (lf 3449251) (lf 13288128572) (lf 1140957195)) (node (lf 8929061901273753084066) (lf 9297996768450533867548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 1004418175020449804) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 1080962877555081268) (lf 15570108504) (lf 99516339626117)) (node (lf 1405158271937331252) (lf 138551351017536) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123709890977949) (lf 134153237332004) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054703836) (lf 1044912086343942156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084564) (lf 6862999522521609830416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 981883680853753908) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 115461539381308) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 12348489764) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 9002893911361545863218) (lf 2617368583)) (node (lf 12550758539) (lf 1135017065582231576) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 860285394489851912) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 122610311200856) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 1099008059235991612) (lf 9731956871)) (node (lf 33538930286613) (lf 8265123215508996046876) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287332377) (lf 1004400583371014164) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248985321) (lf 666609713080860684) (lf 17248985321) (lf 17248985321))) (node (node (lf 14429905047) (lf 963880284506996808) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 119861129461846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1099000915765919782) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 828743699323617300) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 8043645186436697161744) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 7379562422871689527354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 945863686705791044) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1098986069003108388) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 90119) (lf 3227955) (lf 129749620555812) (lf 90119)) (node (lf 6510092321) (lf 1134992876326060056) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 1008911876090396736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1044943978019749958) (lf 1925227) (lf 1925227))) (node (node (lf 9740205143287027277830) (lf 3539297) (lf 1098979471933276216) (lf 9740205143287027277830)) (node (lf 16040452239) (lf 109961632350236) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 1044940126038065160) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 81372987424776) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 1062957271447437380) (lf 1204243)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 122606686879780) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 7453313345080875483148) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 981863889643962384) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 7379517383576880857140) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 909808494495481876) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335435) (lf 3375425) (lf 9002920926362240368678) (lf 1335435)) (node (lf 1315106070263537698) (lf 864790088797028376) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1663051) (lf 1008919572671791182) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 14966997074) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 127555697705016) (lf 80396297311661228071944203)) (node (lf 92487031319405306755432466) (lf 8855247889082935050268) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 76972189777932) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936101522781798484) (lf 7231952413996934955016) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29139004465171) (lf 14362632278) (lf 129755928952906) (lf 29139004465171)) (node (lf 135801968320663) (lf 12482936890) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 909804096448970764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 105562780467216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 8265006135112823734324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 1004418177973239864) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 9003001981259928535060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 129753781469226) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1135009369000722456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241738765) (lf 105013293342740) (lf 6241738765) (lf 6241738765)) (node (lf 7449960527) (lf 16376389748) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940491) (lf 3416479) (lf 111056580591676) (lf 9731940491)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 1044940126306500620) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023667) (lf 8707773004689676255240) (lf 2023667) (lf 2023667))) (node (node (lf 98966046916740) (lf 864793393975787578) (lf 129757136912476) (lf 98966046916740)) (node (lf 12953526455) (lf 119860189937736) (lf 12953526455) (lf 12953526455)) (node (lf 123160135155868) (lf 122606687060006) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007727) (lf 8707908114877520871436) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 7896017190651223769104) (lf 270363) (lf 270363)) (node (lf 97926681115941660810297348) (lf 8043744285419708792884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 120959097602108) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 115454224334884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 8560199075189475590194) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 117653516222488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 105012487749640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 134153237332056) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 286744) (lf 111063828348996) (lf 13892706443)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 103971162662587912732344344) (lf 1004410478975811604) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753999134952) (lf 801717702841630732) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 48929945329673) (lf 123156241842260) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 123159932829786) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 1004411579963850794) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 882786895388966932) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 1008885487811330064) (lf 1826971) (lf 1826971)) (node (lf 113812943986823) (lf 8855301948771138011194) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 990899682979577924) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1062958370958917668) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 1062977062656868388) (lf 286739)) (node (lf 12953329809) (lf 12482723864) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 8265105220901695832128) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 13557555274) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174032212100) (lf 3309923) (lf 7748515317645549535288) (lf 79174032212100)) (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 1098983321566609416) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 12080021539) (lf 8707908145663846449220) (lf 5570453523)) (node (lf 65424767508519) (lf 102266795671606) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 105015708942372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8707691942095406694412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 7600896326860307644468) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 1044940128856637490) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 9932832788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 127554489745446) (lf 7158066364012550996100)) (node (lf 1368103) (lf 963869282075574296) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1008923970718318676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 14765514844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3506545) (lf 990893079266000952) (lf 13624254603)) (node (lf 102816485367955) (lf 819740899725983772) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610133) (lf 891817738975625228) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676543674628493180980) (lf 9127297032) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 16912769148) (lf 1044946171204403274) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 122609640030244) (lf 8389402717) (lf 8389402717)) (node (lf 139105067180253) (lf 9395961868) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 117657408552976) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 7896107282434980642868) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1098983324787834936) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 828760191729549348) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 101167015591986) (lf 13221601413)) (node (lf 58827831861259) (lf 963875879145439256) (lf 58827831861259) (lf 58827831861259)) (node (lf 7315431437) (lf 860264503768612872) (lf 7315431437) (lf 7315431437)) (node (lf 16175194319) (lf 990907373118521426) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3506559) (lf 14764703804) (lf 10537246853)) (node (lf 64325255864371) (lf 927827290783072284) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 1098983321835044876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 105558753935395) (lf 134156257230956) (lf 3691192343)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295900) (lf 12819152934) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105595) (lf 909808493555646484) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 9297969740255699828752) (lf 188431) (lf 188431)) (node (lf 1026930679425286276) (lf 8855419039062914973748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 134155384815676) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 891820483057057828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 120958225186866) (lf 11208417415)) (node (lf 1941645) (lf 138546787287064) (lf 1941645) (lf 1941645)) (node (lf 8781650092016033906830) (lf 891817738707189768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 1062977068226936936) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 113254932439064) (lf 8707773037675025088580) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 113261375242286) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961290) (lf 12819005460) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753999036600) (lf 9395535884) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84628054144109948558278664) (lf 1080987066810892384) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668572) (lf 990896932791222314) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067569) (lf 1044916484390223892) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564815) (lf 783712100156669976) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 1135009369000935482) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551800420) (lf 1062972120760156228) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227943) (lf 990902974870536228) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 101166210285606) (lf 1204357)) (node (lf 303139) (lf 688152) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 963880277192114248) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 122609103208522) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960827576454) (lf 3228009) (lf 108863999754296) (lf 109960827576454)) (node (lf 1974417) (lf 6862999529118679597084) (lf 1974417) (lf 1974417)) (node (lf 48933972369429) (lf 105012755988492) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 9127100424) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 12483584058) (lf 120959567364166) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 12214501430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 14965768228) (lf 6510321755) (lf 6510321755)) (node (lf 70926889558077) (lf 7305793435686459179020) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537051025421) (lf 702640712344371216) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581247) (lf 8264979113515059462196) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 105015708975160) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 134150351650836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 882798990016872490) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1135006070465789976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1080983764853276756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517101) (lf 15570108511) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 3277173) (lf 13153894460) (lf 13624369291)) (node (lf 133603213631667) (lf 7896044218846057807900) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 12818939916) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 7305793433487435923464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 98961684193332) (lf 120960372670546) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 117660629778496) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 122610311200804) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527069) (lf 134149814779916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 138548129792016) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 7896134304032744914996) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 122608834625596) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 97862440861732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 990889780730888242) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 1135012667535654936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1495254456089526284) (lf 105012487553032) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16040911055) (lf 1062964973599031378) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 878300893047848976) (lf 120952453791804) (lf 5301739535)) (node (lf 29140480991253) (lf 1080949679992766492) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 1004393986301149204) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 8117513223126915891208) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 1062970465587003480) (lf 12282159251)) (node (lf 32439015923739) (lf 14630469716) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 122606687289382) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 91269397528596) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 8043618164838932889616) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 7379562420672666271798) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 13153894463) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 107758045659172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490139) (lf 990889780731117618) (lf 1122313)) (node (lf 61026049810471) (lf 1080987063388209176) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 12818907144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 630578718649188360) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784712) (lf 117660831105048) (lf 127556503011396) (lf 1224996691971784712)) (node (lf 134702322573461) (lf 138550143057966) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825607806998102042) (lf 1004418175557320724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 1044912086343516172) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 9663873040) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 810743596075876398) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1004403883919212594) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7748515297854340235284) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 900825484228100160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621357445551784008) (lf 1004413780866187334) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3195179) (lf 720932) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 990907372917112868) (lf 90117)) (node (lf 6509830169) (lf 981870486713761816) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 7896134310629814681664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 108864469663814) (lf 15638241481) (lf 15638241481))) (node (node (lf 9739988966106397196292) (lf 3473761) (lf 12348522552) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 100066027552796) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 105012487979016) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 8707493781512778776584) (lf 7986913395) (lf 7986913395))) (node (node (lf 10805715085) (lf 837759151358033948) (lf 9002956971651933814852) (lf 10805715085)) (node (lf 1098979476296319124) (lf 113261777895476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 1062954525352886292) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 801717703512834060) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 900799095143333904) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 981880382318870574) (lf 68723839311901) (lf 68723839311901)) (node (lf 843843) (lf 1004411580500721714) (lf 843843) (lf 843843)) (node (lf 17249050817) (lf 108861583835156) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335431) (lf 3244349) (lf 108862791794726) (lf 1335431)) (node (lf 1400995) (lf 810743593928343576) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 9298167929425630068808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3195245) (lf 9002920936257845018680) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 7896017197248293535772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 1004400582834143244) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 97865662087176) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 13825761358) (lf 13556711498) (lf 14161240211)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 111063492804644) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 98965710602256) (lf 51131384569869) (lf 51131384569869)) (node (lf 70922862567481) (lf 864790090139303988) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 12348809272) (lf 1990851) (lf 1990851)) (node (lf 3457291) (lf 1062930883168370708) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 11409227818) (lf 2483200005)) (node (lf 819750800901554310) (lf 963872580610506776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315480645) (lf 8855446079352376918102) (lf 7315480645) (lf 7315480645)) (node (lf 7584211047) (lf 15839518828) (lf 7584211047) (lf 7584211047))) (node (node (lf 1946263563) (lf 3187075) (lf 108857557303356) (lf 1946263563)) (node (lf 8929043885775664726162) (lf 7379562406379015110684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 105012756414476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 108860778528776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 837769597188259894) (lf 15838576728) (lf 810733704834072708)) (node (lf 1405154423445291032) (lf 113263120072776) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 139103053766813) (lf 134155384815652) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 1062926485121859596) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489084556) (lf 7084360451406527102992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 1008905279020630068) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 122609640030268) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 1098979471933243428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 108863597101106) (lf 4765048839)) (node (lf 15772115115) (lf 963883575726948376) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 1004400582565707784) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 127556167467096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 981874338628845584) (lf 7453376426261984362564) (lf 11745239183)) (node (lf 64325524332597) (lf 9298140883638609985564) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972287513) (lf 1004403881905946644) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248985273) (lf 7231790286609372577804) (lf 17248985273) (lf 17248985273))) (node (node (lf 963870385950048390) (lf 1080977171206242382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 123159664394326) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 882810541734133802) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 7231952420594004721684) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 864793388674187322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 909835981346619428) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 134148203937828) (lf 155655)) (node (lf 10805813393) (lf 11677319192) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 1080969471202066496) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143287027277828) (lf 3162467) (lf 7305793459875714990136) (lf 9740205143287027277828)) (node (lf 131403384971431) (lf 113260167282716) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 1044909887320743944) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 666607517547266056) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 1098986069003272260) (lf 3422724115)) (node (lf 31339772796967) (lf 123157382692916) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 105014769303588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 101164465455116) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 1008885487810838544) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 819754093865517108) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 8117477200926966628372) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3408193) (lf 115459861659686) (lf 1597579)) (node (lf 1315106069256880132) (lf 900818886352863256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107553867) (lf 1135020364117213262) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 1564760) (lf 7584194667) (lf 7584194667))) (node (node (lf 9597722763) (lf 3375473) (lf 129754720993336) (lf 9597722763)) (node (lf 102816619602099) (lf 9297969746852769595420) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076821) (lf 122604942229516) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936101522781798452) (lf 7305739390291907379208) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 14631067738) (lf 134153975529546) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 119859250413626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1826852) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 8117477196528920117260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 109960827043856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 8855301945472603127860) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 990896933730746424) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 91263491948580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 990885382684606506) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 900825483422728216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480589) (lf 105014769737770) (lf 7315480589) (lf 7315480589)) (node (lf 7449731119) (lf 115461539430482) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3539325) (lf 990902974870536252) (lf 10537246859)) (node (lf 33538930286643) (lf 8855301932278463594524) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 1044957718492545036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023655) (lf 115457848393736) (lf 2023655) (lf 2023655))) (node (node (lf 810733704834072708) (lf 1008908582051905594) (lf 134155183489116) (lf 810733704834072708)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 1004410480183771174) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 765693303332306964) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 8043591143241168617488) (lf 778273) (lf 778273)) (node (lf 125907571875973) (lf 8265105214304626065460) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008067021611204) (lf 122610311200828) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490073) (lf 5906071588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 9002920932959310135346) (lf 13355786375)) (node (lf 1400973) (lf 119852807913496) (lf 1400973) (lf 1400973)) (node (lf 999912930287337614) (lf 122604673794056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 134155384815704) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 1335320) (lf 909834882774548548) (lf 11745222791)) (node (lf 33538661720085) (lf 102266258800686) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565912) (lf 1004411578487455764) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153056760913526968) (lf 76969840771084) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846101) (lf 123158389325908) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126004372998078634) (lf 131956025983066) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537184) (lf 11409285162) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 9932603412) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 9298059835337991585850) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 1004423676336767044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 13556596772) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 1099008059235991588) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 12885426200) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 8855401031261475225664) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 13556768842) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900799099506311300) (lf 3342691) (lf 882806687940509752) (lf 900799099506311300)) (node (lf 1974447) (lf 131951865233436) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 1099000913752653832) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 74770817515528) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 12080930868) (lf 111063962566726) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 101161445556260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 882782497342455820) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 6641530507245635469328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 837768492375031860) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 1062954527366152242) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 120956211920916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3522881) (lf 129753513033766) (lf 1089541)) (node (lf 30239724199943) (lf 981883680853491736) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 1080981565829988436) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 14764728412) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3539313) (lf 1098979471933505592) (lf 11476787339)) (node (lf 133603213615283) (lf 7084387479601361141788) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045637) (lf 1004411577950584844) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101521842143284) (lf 74772696760328) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 83417800140907063963435012) (lf 878300895061114926) (lf 1062960569982320714) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 12818513956) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 120955675049996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 119856431841296) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 8043681235024925491252) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 1099000916973879352) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 97860561813540) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 9002839868166017318962) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 981890277923356696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7315628045) (lf 1004379691844468744) (lf 7315628045) (lf 7315628045)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 3539327) (lf 15570108476) (lf 702640716170477700)) (node (lf 33538661834789) (lf 963856087936303132) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348821) (lf 1099000914021089292) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 105558753960000) (lf 990907372917162066) (lf 5838675991)) (node (lf 33539064487963) (lf 131955220676686) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 11140849702) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 9932406804) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 7084369458605781860368) (lf 778263) (lf 778263)) (node (lf 1026930679425286276) (lf 9298167918430513791028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 891820491177246788) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 909834881834975268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 127555295051826) (lf 13355901063)) (node (lf 15839084684) (lf 981902372551442456) (lf 15839084684) (lf 15839084684)) (node (lf 1728595) (lf 1004411577682149384) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1099008066416705644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 113254932701208) (lf 115461874925636) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 11677630510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 9932890132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140753864818872) (lf 945832893064970252) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84628054252200188107210772) (lf 1135030264486920288) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 138554572243056) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958095008) (lf 1044940128319766570) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 1098959680723976212) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 810733698323546136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023044231) (lf 8265105217603160948794) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 1098986074036666436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 1044946171204288548) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 11140562982) (lf 1335429)) (node (lf 319523) (lf 14362001432) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1008916274136907848) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1004423676739420234) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960827576452) (lf 3260777) (lf 891813887195267128) (lf 109960827576452)) (node (lf 131954281660560) (lf 7084360458003596869660) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 122604942032908) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 74772696563720) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 12885426211) (lf 127556637229126) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 107764957872164) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492541) (lf 7453367388276404027404) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537319477269) (lf 7895909104260166680592) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 8855274923874838855732) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 122607895019576) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 945837291514511380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 11408998442) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 900819985864507416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053955576127045770) (lf 1080987063388209236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 15571083368) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3309941) (lf 107758045659196) (lf 13624500363)) (node (lf 133602945163411) (lf 8043618171436002656284) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 9396019212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 7453367386077380771848) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371454885892) (lf 107214463991860) (lf 127557442535506) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 127556167467044) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 945832893468000268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572181645) (lf 6641611572038928285712) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 8043708256622689763380) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1564732) (lf 7852564517) (lf 7852564517)) (node (lf 3424531) (lf 990889780730806308) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 1098976173398392882) (lf 1543577607)) (node (lf 12550791339) (lf 109956800512024) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1062972121699680338) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 819744752043212816) (lf 127550328864828) (lf 3154239499)) (node (lf 64324987412517) (lf 1134992876326518812) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348761) (lf 860280997248581652) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577896681) (lf 990866690986934280) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 1098999263142838360) (lf 14429642899)) (node (lf 67623924949035) (lf 15033172052) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 1004423674323501094) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 93468420816916) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 7600923328666862616592) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 864791189650931766) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 13154902084) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 990899676335603748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 1098976173398622258) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 1135030259721961496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 9127583752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952557) (lf 7231754255613330292744) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 123156241842200) (lf 129755526299716) (lf 1224996691971768328)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 122605479329812) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266875) (lf 1062926485121433612) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107144219) (lf 783705503086870544) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 8043591159733843034158) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 122607492366386) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 882786896731209748) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 900805692213133336) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 7896107289032050409536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 13289119814) (lf 16175145191) (lf 16175145191)) (node (lf 3244331) (lf 14764703780) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 120952453791780) (lf 155653)) (node (lf 4362346513) (lf 1008892084880637976) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 963875879145603136) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 122608834773062) (lf 16175145161) (lf 16175145161))) (node (node (lf 9740205138888510980100) (lf 3490145) (lf 990893079265771576) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 102265050841116) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 122604674023432) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 666607514057605128) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 864780749122306076) (lf 990899676335767620) (lf 10805715081)) (node (lf 134152566751380) (lf 12080283700) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855819) (lf 1062972117538930708) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 97865930522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 927820693310210064) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 6863008549512073887796) (lf 68723570810909) (lf 68723570810909)) (node (lf 843811) (lf 12819251250) (lf 843811) (lf 843811)) (node (lf 2105585) (lf 111060607123476) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597575) (lf 3277117) (lf 9002902911963730853926) (lf 1597575)) (node (lf 1466531) (lf 927837185984806936) (lf 1466531) (lf 1466531)) (node (lf 127556839325832) (lf 963883575726997582) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 14094426194) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3244397) (lf 12348751928) (lf 2885902347)) (node (lf 92487031319406406334308386) (lf 8043591149838238384156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158293) (lf 860288693293219852) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 7748434226463977652232) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161436819) (lf 1335380) (lf 120959835799626) (lf 14161436819)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 122609103093796) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 108861046964236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 100065222246416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 7896071253637961613364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 14966784056) (lf 1990819) (lf 1990819)) (node (lf 3522827) (lf 1098959680724205588) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 120957688315946) (lf 4630683653)) (node (lf 1035927981531652258) (lf 1008908577555300376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5033730061) (lf 9298167939321234718810) (lf 5033730061) (lf 5033730061)) (node (lf 7584211023) (lf 16376127604) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946296333) (lf 3219847) (lf 1098987168514752572) (lf 1946296333)) (node (lf 8929061900174174208146) (lf 864776895999770652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 122604942458892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 8707754990291166740488) (lf 7986896951) (lf 7986896951))) (node (node (lf 85771907383428) (lf 864791194952532022) (lf 16375513176) (lf 85771907383428)) (node (lf 106115288719541) (lf 13422461000) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103322218653) (lf 1004396186532397094) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 1098955282677694476) (lf 1056891) (lf 1056891))) (node (node (lf 990878240020267148) (lf 7600869285471334072336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1080962874132299828) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 12818513980) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 108856349261860) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 9002902918560800620594) (lf 9597689991)) (node (lf 15771984011) (lf 1008919572671741976) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 860288693024784392) (lf 131405532717199) (lf 131405532717199)) (node (lf 70926084186217) (lf 129755190755416) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 108864805060676) (lf 13892722831)) (node (lf 31339638464533) (lf 9298167905236374257692) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287234073) (lf 122605479100436) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443580601) (lf 81373255860236) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 117660831105108) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109979) (lf 131955757547606) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555800609) (lf 1004410480452206634) (lf 53332555800609) (lf 53332555800609)) (node (lf 2023647) (lf 101165002326036) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 8855301925681393827856) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 7896071256936496496698) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 107764958036036) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 13288128548) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 1062970465587003428) (lf 155659)) (node (lf 12953329821) (lf 12080021528) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 1135012667535818816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 1098987173548294214) (lf 7315742763) (lf 7315742763))) (node (node (lf 110510650499207) (lf 3195235) (lf 7453367412465659838520) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 10469670940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 1062954524547579912) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 8117233999950018412552) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 8707854102468317904964) (lf 5570207763)) (node (lf 65424767508531) (lf 131953475846196) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 105015306240036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 7748461250260765179916) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 1080943082922508304) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696718364) (lf 9297978767246163886132) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925349) (lf 122607492595762) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 8560199058696801173524) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3440961) (lf 11140792358) (lf 1335443)) (node (lf 10773348927598900822020) (lf 927840484519739416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181262859) (lf 8265105228598277226574) (lf 7181262859) (lf 7181262859)) (node (lf 8389533805) (lf 778328) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3457393) (lf 134152767569976) (lf 10403029131)) (node (lf 100617462112403) (lf 6863008536317934354460) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610181) (lf 882810539720867852) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781667380) (lf 101164197019656) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 46731190542357) (lf 15033720928) (lf 945866978328461386) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 115461539381284) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 8707773006888699510796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 113259361976336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 7600959377255090946100) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1044936275599810616) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 11140382756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 8707854088174666743850) (lf 13221568645)) (node (lf 1400875) (lf 927847081589604376) (lf 1400875) (lf 1400875)) (node (lf 7315628101) (lf 107764958093380) (lf 7315628101) (lf 7315628101)) (node (lf 16175194347) (lf 122609640079442) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940485) (lf 3359103) (lf 14093533244) (lf 9731940485)) (node (lf 31339638579237) (lf 9298023790048298139676) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 1062954524816015372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 9127526408) (lf 2023639) (lf 2023639))) (node (node (lf 98966516703364) (lf 1080966176089964602) (lf 129757942218856) (lf 98966516703364)) (node (lf 105565532897460) (lf 131954818023496) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135030266232520860) (lf 1004411579695415334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 801722100888141844) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 8264952072126085890064) (lf 221199) (lf 221199)) (node (lf 125357748953282) (lf 9298122882434240004148) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892455) (lf 127556167467068) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 120952453562404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 115460666966066) (lf 11208351879)) (node (lf 1941675) (lf 123151745450008) (lf 1941675) (lf 1941675)) (node (lf 1071978770998050958) (lf 882810539452432392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 1062972122370768988) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 548888) (lf 8117477227315245695044) (lf 13892706439)) (node (lf 64325524299813) (lf 105564793733166) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691760790363645214744) (lf 909832138022010900) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753999134904) (lf 882782497342259212) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48932092846089) (lf 1008923977362178134) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 138553095848026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 945860936517435434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1827007) (lf 81369766526996) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 8855446040869469945872) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 1008908577555513402) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1044942878508122180) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 945866977925742628) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 97867675353126) (lf 1106053)) (node (lf 15101075617) (lf 13422362648) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 9298140903429819285568) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235))) (node (node (lf 900799099506311300) (lf 3178857) (lf 8117450199120411656248) (lf 900799099506311300)) (node (lf 1581201) (lf 138548935098396) (lf 1581201) (lf 1581201)) (node (lf 48933972369477) (lf 860268902083624972) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 882780298319003656) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 12080144436) (lf 115462009143366) (lf 10134659219)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 122607894986788) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 9395732492) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 7896044232040197341236) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1062972119552196658) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 127553281785876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3547567) (lf 134151559610406) (lf 872488965)) (node (lf 56628540203047) (lf 1008905279020367896) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 1135024762163740756) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484331) (lf 14967079004) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3178869) (lf 8707854095871248138296) (lf 13624270987)) (node (lf 133602810945683) (lf 7379535384781250838556) (lf 133602810945683) (lf 133602810945683)) (node (lf 51132995510293) (lf 909832137485139980) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549875) (lf 990866690986704904) (lf 16980549875) (lf 16980549875))) (node (node (lf 83418980732527781374738436) (lf 927848737702264884) (lf 8707854105766852788298) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 113262583201856) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 14965997604) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 127552744914956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223348365) (lf 123154966773776) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 9298059832039456702516) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 107764957872188) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 909824986230177828) (lf 3457297) (lf 3457297)))) (node (node (node (lf 882786900221427845) (lf 3440975) (lf 11945869362) (lf 882786900221427845)) (node (lf 10994736881380318601250) (lf 1008911876090232856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1495254456089526340) (lf 860268901815189512) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16040943823) (lf 1044950575089516626) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 734172510832263184) (lf 15838576700) (lf 1171471)) (node (lf 33538661834773) (lf 981870486714220572) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106603593) (lf 105013292859412) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 981890282822516800) (lf 1098993765584666706) (lf 3691175955)) (node (lf 33539064422427) (lf 138552290541646) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 14966636582) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 945837291111481364) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 7084387473004291375120) (lf 778255) (lf 778255)) (node (lf 125357547602052) (lf 837769591886659638) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 13153894436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 129754318340146) (lf 13356032135)) (node (lf 1433647) (lf 1008923970718318616) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 909832137216704520) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 5460866824533992112136) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035172900632860393480) (lf 13086916632) (lf 13154058308) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 14966489108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 76971719819276) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 1135039058432458864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 7084360467899201519662) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 1062972119015325738) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 7453367392674450538516) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 8855401027962940342330) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621353597059760200) (lf 1099000917779185732) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3326247) (lf 1062960569982205988) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 91265371176998) (lf 1597573)) (node (lf 352291) (lf 15033171992) (lf 352291) (lf 352291)) (node (lf 127556839325892) (lf 1080973869248577608) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3309929) (lf 9002902921859335503928) (lf 1138699)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1004393985764278284) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 91268592222216) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 12886237248) (lf 129755660517446) (lf 12013723795)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 122608700391460) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 107761535320076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 9297996781644673400884) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 8117513229723985657876) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 107763548586026) (lf 1409392645)) (node (lf 100617059360903) (lf 100061195714584) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 1135030259721961556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 15838576703) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 990899676335603772) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 8264979100320919928860) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400518164) (lf 14966423564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549813) (lf 107761266884616) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371656237060) (lf 1008905283517022260) (lf 134154512400466) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 123158187999296) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369885) (lf 127550328922148) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 9002956940865608237068) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720662262378037388) (lf 7084333429808762830864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 8855364995867386429492) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 778300) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 1098976173398310948) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 107764085456946) (lf 2617319431)) (node (lf 11745452171) (lf 963880277192015896) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879339945998) (lf 1004393985495842824) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 1098993770618060882) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 134148203937852) (lf 5301985295)) (node (lf 64324987412501) (lf 8265105201110486532124) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106505241) (lf 1004396185324437524) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577896633) (lf 1062924286098604040) (lf 16577896633) (lf 16577896633))) (node (node (lf 12282159239) (lf 109956800512035) (lf 1062977062656868440) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 16107044948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1044926379995160614) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 97866467393556) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 864770298930003984) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 9298023804341949300790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 13154115652) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 1044942872669356068) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 8707854092572713254962) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 1135039055815114776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 14966390792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 7453115184498247565320) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 123158389325848) (lf 134153572876356) (lf 9731956877)) (node (lf 101167217918100) (lf 102266661453876) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 990896931314827284) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 747674507984289804) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 810727101253746704) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 8117450179329202356244) (lf 2105597) (lf 2105597))) (node (node (lf 6509830173) (lf 927827290380009496) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 8265042170506912530496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404873) (lf 13288333382) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260715) (lf 15570108452) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3162419) (lf 127550328864804) (lf 286725)) (node (lf 6509830161) (lf 1080949679992307736) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745223) (lf 981890277923520576) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1004423676470984774) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 1062950674377441336) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 105563585773596) (lf 16040452263) (lf 16040452263)) (node (lf 133605361344659) (lf 990896930509520904) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 666607515668217864) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 927831143905607708) (lf 1044942872669519940) (lf 720655664502898824)) (node (lf 134152768102548) (lf 117659824472116) (lf 134152768102548) (lf 134152768102548)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 7231952416195958210572) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 79170474541072) (lf 14698127515) (lf 14698127515)) (node (lf 11658630518499585720348) (lf 7084369478396991160372) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942187) (lf 11946156082) (lf 942187) (lf 942187)) (node (lf 2105569) (lf 7748542319452104507412) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1204363) (lf 3350935) (lf 111061815083046) (lf 1204363)) (node (lf 1315079680977813508) (lf 837768490630152216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 127556839309448) (lf 981897974504915022) (lf 127556839309448) (lf 127556839309448)) (node (lf 1941613) (lf 14093639762) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3342701) (lf 120958627840056) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 8264952078723155656732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076869) (lf 105012756185100) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 8117369107938839773192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1220629) (lf 1597524) (lf 127556905664586) (lf 1220629)) (node (lf 100617327796375) (lf 113262180548666) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1564708) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658419772) (lf 111060070252556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 102264245534736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 8043645206227906461748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 945857083193573432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 8707854076080038838292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 127554758180906) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1080966172666970136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628107) (lf 9298239996915272777818) (lf 7315628107) (lf 7315628107)) (node (lf 7584210991) (lf 16375513183) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 13556596796) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 7896071240443822080028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 990896930777956364) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 111059801817096) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966516703378) (lf 1080963977066709046) (lf 127558113624156) (lf 98966516703378)) (node (lf 12416639157) (lf 117661166649416) (lf 12416639157) (lf 12416639157)) (node (lf 138553499295962) (lf 1004400584578973734) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056879) (lf 8707854071681992327180) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489035404) (lf 810727103401459728) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704851525) (lf 1135006070466052148) (lf 5704851525) (lf 5704851525)) (node (lf 15906676933) (lf 14965997628) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 491556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 111062620389426) (lf 10134560903)) (node (lf 129205167055019) (lf 1080977167783411736) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1004403881100640264) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242088) (lf 129757338239064) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 1080953530431176720) (lf 8707755023276515573828) (lf 11745222795)) (node (lf 64325255864357) (lf 98967723868206) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691792317210438565960) (lf 882810540257738772) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248886969) (lf 7748299120674179547148) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 119859854393428) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 138552827412566) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695256) (lf 891817740988891178) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 900799095949033488) (lf 1564827) (lf 1564827)) (node (lf 127007486189767) (lf 8265006138411358617658) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 122608700555332) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 108857557303332) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 1098999263142838308) (lf 548875)) (node (lf 15100813469) (lf 12214255640) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 8043744292016778559552) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 1099000917913403462) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499205) (lf 3228003) (lf 107764488110136) (lf 110510650499205)) (node (lf 1581231) (lf 117658213859356) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 1062972116733624328) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 11678277678) (lf 9003002007648207601732) (lf 3422773267)) (node (lf 31339772698647) (lf 138550545711156) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 122607492284452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8117396131735627300876) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 85771570872336) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 7379535397975390371892) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8707773011286746021908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3473729) (lf 120957419880486) (lf 1597587)) (node (lf 10773348927598900822020) (lf 98961684070424) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829174300683) (lf 981902372551442516) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788193594314408036) (lf 1826904) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3482023) (lf 945857082723811384) (lf 11476770955)) (node (lf 133602945179827) (lf 7084369465202851627036) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972254741) (lf 1004410478438940684) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 828737104132898824) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 16107462768) (lf 990902974870650954) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 131953878499386) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 115455096930340) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 115458116829196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 9664364560) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 900818887158333492) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 1062954527768805432) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 11408850980) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 828760191998033970) (lf 10000375941)) (node (lf 58827831894059) (lf 105558753935384) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241689613) (lf 12818571352) (lf 6241689613) (lf 6241689613)) (node (lf 16175194343) (lf 990907379560972370) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3383707) (lf 720956) (lf 10537279629)) (node (lf 31339638579221) (lf 9298059818845317169180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 1062972117002059788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023607) (lf 120955406614536) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 1135009371618508858) (lf 134155988795496) (lf 1237015)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1004413778718703654) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 81367887282196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 8855247882485865283600) (lf 778267) (lf 778267)) (node (lf 109964384813188) (lf 8265123228703135580212) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449944167) (lf 134153237332028) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 134148203708452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 11946098738) (lf 13355835527)) (node (lf 15906201741) (lf 131948912214040) (lf 15906201741) (lf 15906201741)) (node (lf 1071978770998018190) (lf 1004410478170505224) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 1098999268176199772) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 109964249595928) (lf 8560199085085080240196) (lf 13892968591)) (node (lf 64325524299797) (lf 109962840309806) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 1004413777510744084) (lf 1794139) (lf 1794139)) (node (lf 135256306679992) (lf 909804095509135372) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84626873552489231146975240) (lf 1008926176385433690) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 131956428636256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450662432) (lf 105014769680426) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 990873288056471572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 10469212184) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 1080966172667183162) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 1062957277017636932) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 111056580591652) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 828753594928267302) (lf 1138821)) (node (lf 1008911880453062800) (lf 13825064984) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 111063492919370) (lf 16846266603) (lf 16846266603))) (node (node (lf 109960357789828) (lf 3211625) (lf 8707746009480191049784) (lf 109960357789828)) (node (lf 1974465) (lf 6715425576528734748700) (lf 1974465) (lf 1974465)) (node (lf 64327403610195) (lf 1004384090159480844) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 891787497707962376) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 12215148598) (lf 13288276038) (lf 10403094675)) (node (lf 65424633258023) (lf 113261912113206) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 12818284580) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019261) (lf 76971720015884) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025429) (lf 7084252365015470014480) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 8043618184630142189620) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 129752305074196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 828755793951522858) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 1080962874132037656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053962173398212802) (lf 1008926169741606996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175177957) (lf 15570821224) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3195253) (lf 909834881834975292) (lf 11476885643)) (node (lf 102816619585683) (lf 837755298235498524) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 9395757068) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662517) (lf 1044909887320457224) (lf 16443662517) (lf 16443662517))) (node (node (lf 83418980840616371656237074) (lf 98961684070435) (lf 14093582418) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 12885590080) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 120959097602084) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 129751768203276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 131951059927056) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 927840484922605620) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 108864469516348) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 11945787428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3457359) (lf 97862440943666) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1080969471201902616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495245658788495372) (lf 1004384089891045384) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16040943791) (lf 1044950569250971730) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 10939924496) (lf 16375513148) (lf 3154255887)) (node (lf 64325524299827) (lf 1008892084881096732) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603545) (lf 122605478903828) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 945830694444744712) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 9003002015344788996178) (lf 5838921751)) (node (lf 67624059232299) (lf 14362001492) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1004418176765280294) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 990873288056274964) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 837748701165731856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 945863679390810148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 134152364916786) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1080981565829988376) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 1004413776705437704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 630578717038575624) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784716) (lf 117658683621400) (lf 120959433146436) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 131953073193006) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 945860935041040404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 990868890009763852) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 702640708586242064) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 7600869301964008489006) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 1098983323848310826) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969249) (lf 107762072190996) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 837755296490422296) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 9298167921729048674362) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621357445551800392) (lf 909835989198389318) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3162411) (lf 14093533220) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1044926379994873894) (lf 1138823)) (node (lf 417827) (lf 16107044888) (lf 417827) (lf 417827)) (node (lf 110514207752328) (lf 1135017065582329928) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943787) (lf 1062960575552520266) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3342697) (lf 111063023042616) (lf 2885787659)) (node (lf 32439284441139) (lf 7600869292068403839004) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 860280996711710732) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 93467615510536) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 12885450816) (lf 134153707094086) (lf 14161207443)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 108864469516324) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 882782498684698636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 7379562419573154644020) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 909832140437930040) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 9002956945263654748180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 882798991359115306) (lf 2483134469)) (node (lf 127005875364007) (lf 864793387331960856) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 1135039055815114836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 15839256684) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3252619) (lf 1098986069003108412) (lf 1155085)) (node (lf 6863008549520194945170) (lf 8855274910680699322396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 945860934504169484) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 882780299661443080) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 14764703832) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 131954281152576) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 139103322218715) (lf 129757338239012) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 990868890010189836) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8117288054694580748428) (lf 8855220860888101011472) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 963869282075836468) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1826876) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 101159096746020) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 882803389405626418) (lf 4764803079)) (node (lf 15772016811) (lf 1008916274136809496) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339913230) (lf 860280996443275272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 1099000918718709842) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 1098999263142838332) (lf 9731956875)) (node (lf 33538930286629) (lf 8855401011470265925660) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 860285395295158292) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577798329) (lf 9003074032256896827400) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429642887) (lf 109964249694280) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 16912449620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1062972118746890278) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 801722103438393364) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 7896071233846752313360) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 1008906378532257846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1062957271447273508) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 9003001997752602951730) (lf 40133852209159)) (node (lf 11745452199) (lf 95667980976156) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 945860934235734024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 76974940848136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956873) (lf 10940022812) (lf 945863679793578052) (lf 9731956873)) (node (lf 134152768102578) (lf 105565196386356) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 91268860657676) (lf 16980599027) (lf 16980599027))) (node (node (lf 85232590957988797898440714) (lf 837748699420622864) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 864786791604420654) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 1004410480989077554) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 8707745989688981749780) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214797329) (lf 85767544340504) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 14966898758) (lf 15638257865) (lf 15638257865)) (node (lf 3309867) (lf 15838576676) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p34540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b67d4910f0946455a91bc3b5008a04e491b83c8891b1a7c246526b8306032c0de448d824a1232934c5530ef615ac8e683aaa4cf0f0431285a686db0e6c1b652658236123a931c01d004a0242930d25724b5497e025814524bb0084048525b80d2092292cc55d0abe122292bc5e70bc61dba92ac25b06d50a9e10f82a6a4a70f0c08d848c9db31c141b64ed79dae3b6424c8eda9daf12ac24f8ed687671e0c1d9525187861232927c5d300be17d4926c087249722743d0c87b0f4149260258096a31708842ef82449003462c400524781ae09f21b7c39b06dd49161cd870506dd3d1e0c281c29e5716bc2fa4f238cb6195c2d344ed898213b2790c21d013e09622bbc78b0aed3c6e78d8f231e42110c7a34f239e363cac2208f229e5b10442d783c89e57111c78dcf2d1e56113478d52438eb61d44378510d88921114886524187361a4434a836aa47f08740538258907b21ec41e523d821a010c17884a5234248ee8cd81388f8321ec3e052398cfa19dc3b75237907e1f0e41387c2a46b16542cb87108f3b17a43ce47ff8b7e177c8f947fb8ec21d743ad823f066607ac14642418ec21d74120828c8f1b0e643c6821507651fc63c685748f6b1e0c39f4155840e1ddc2a98647072e035c1a7887d1106233c45787d9100223343da88ad246609f407b80f90cda19bc12685d500ba027c01a860d0b5609643ff87fb10f622fc3cb888f0fe2004c2c4823b02aa1b140eb874f02ee1bd41b752338c8e0e5c06b827aa4631dd41d4522f8aa61ddc2b6522d8c5a17ca3a1c0cf01961d0c0368030a45708743438351054a202412a52298fee1f82913d1f30efa1dba912c3bf0ac2157c1fe521d8f1a4872911c6df0dce1dba910c169096204e205ac28d016a03bc21d521f814e095a403c8c3100d48762ad82150aed486e0728106a433486487d85b922a148662d985b521f9485e2d386b50c79485687b85b92295484e092849086330e5418c46f38de620e28e4c391239148461df806f01de0ff2123c22100ea0a1c123520f863a1e72906c4d309b629c2905d0f5089a44fa904d0f508a23cc2903c0b1087148160c381830871480e2af916d006206040f95201905247fe4678800a3fb077c0f88106a3f7154c2b681a523f321fc8fbc8c90fa147d68c58850a3e71c0437f85a6a3e3187432f51ef8442091a8f6c0b108751e76110879ca3d747ac87d91dd21d147ae8f5844508863cda8f5d12908a23c9a8f4c621087610dc01487070b4d479e76984431d8d47961cc83b2a3c7073407b51e18e06150c39f51df82f613da8eec44b08863c72236c56101de11b28edc0b1087947662a18740a3af3af48eaced308a239fa8e9d1d321f6113c79b51d3889a114c78e51d19e66452422890f6a39f154c10491c90ada47364188885910e22128e5c7890dfe1ad439d51c984120eb28e3c6fd02fa0d728e2c55d07361c3c3b743d180a60f420e3c69f024a0b0a0e2c1c503b2071a8e1c2dd0972042c09d422d8b6208b28e0c5d700c60f828dfc0b70b3616642ca8269031200c28dec22b237702143cfc7e30de723143cf46ef8de61d4c37751b98f2220da114c219045108be10c803f045d46de10c91b585da08ba452c8bf114946ce17691b18e3e1ac28d7c6d902c20cba8d6c219045d46ae00f8017012946a60dd8144a34f168c2c783d4a34b1a7438782c4a3471294086813aa34316ec178822ea33f1b640b084cca33b04ec8cdc7e70f7f22a43df51998db61b843b7414d80a20f420a3c7030a1d026e0a68019028d026604d80150131465e2ad8576a3270f048c951958bbe0c8c03882488287045c0a151938c4a02ec21d51918e1a0daa8c3c57f0be5045e08b811503e51fb640388c31169001e2ea80070bea461c3f6446d8cba11b28b1c5610cba11c21e7c3bd079d1d0e0d781b5019607cc08a91628e831d043a88742a2c708840698031035e06d48b1518f80e600c2846c22505f242323fac56108d91e663cc87f4908f21ec423518d8e9e19bc466918b919e22aa425c8c3109521061de83d48f231e44420518982320522003c0070002175411c5187918622528c0c3bd23011fde46187f690c3009c0a547958f2a218244bc5d307bd1e4e3c98896a30b17d42c086a890871e4c4215183877a0f4a3f7c8c50fdd46062e483d4a2ff04640a5517d8fde23143fc517b91861fb2409c7ed1186204a404c80922f322fc3fd51778baa17d28bac11b029545ce07d9171910645be45787b4a2db056c0af8030a2d705740ac8030a2d31c0c0c3850e8f3b01d412443ab87220eaa3cdc6470eee155406b82070ada21f4441879d0f3621d43da88ad09ee03dc225866ca2cf02cc1408268a2cb0bd408c82c2a1431134767508d82321a54161505b83b6078c0e150538306061c21e5051a0a24284228908ca0a3112c22290969f871d643ab81b1036e07ca7d8c1dd03ca070a115c21904550b467d882d11f853f3e8288fcf05960b7c7db4fcfa0aa0b347e342d185a23f3c166905a9f7b1d643a8826106dd3ec67d882e305960b7c7de42d185a20b9c7d94fc3a2ca3ec67e182d705da3ec27e1cfc305a6414a8b2cfbf209e0b6c8445051a0a23f041699082a2c701c40f9516180a20f528afc04f02953b8624a84a71f3939de73b915f006a00e4770515f9cee3a1401f8e749cef00dc01e80431ced) (ReplayFast.packedGroup 6 0x47e60d491f90ad922ce41988b2a4f3084c2ba5277a4aa15ba937c20f0ae91f2e3e58830812b47a404a52618ada495644288b0a49f21443d75247852a026291ec5df24b51f4e8b787d2a4631e5441d522b888a3f52910c72b111621fa90fd2af22e203e290bc20f232d47ee3d1887ca3d3019403381f2a2e745cc95751df83ae1f7a8e9c0f70cda1ee445951d18b724a6a8e7c6510cfd470e1f284ce903f207c44451bd824a1a7c16251b7802a00840a54155873605528d9c5ab24591d0e0278742a343171490b51858b5a46123cdc5190f35443611092a29e5b102c92748d384424982468c1fd23f5233e16b922a816b0f0405a48cd807246f2464d28324dd231e01b9220918b16ec8d943918722473a461d1d323a123061cd929e917f157493c48b98aaa49da457c44b221922b601d8f2c91530e5c92348a1873e49523f8c55b0fe11ffe11087fe912f0e449184893843248f2448c611243d223e2aa91de910f0edc44b487b8086468243cc5bb236d08b610c822c906b0f048f443ad808a470a151c21f0545089e10c822684f70e441d64255872e09ea10ec21d04a9096610e825884af087412b4431877210c22b6c5530ad90f6e1db83da87c30edc1f0431b872a0c6a11dc21b047508de10d82368473086c11c427d872e09f2129c21d04a50aa610f82a8854b087c15243a987220ea21d3c391074d0e961c883a488f70eec23d43dd876e0f721efc3b707bd0f8e1db83e288ef0eec23b447f877611fa23cc3bb08f113ce2aa84f289ef155427b445d8ab21172278c55509e11e9641a87a4815320d40544833906a20ca40fc835103d201641a88048f7320d43dc41d7910e075a3eac8870fa9213e443884e90b3221c42c4827910e21e23dbc8870f6d1f2e44387ca8fd7209c3f5401390f6004a439c87b10e51eb643d87ac90c721ec4314797915e1e5a446c8af1159215e4578856822723040894869918221a2406c8c1101921ae460886a911723244634877919221da433c8c910cd2136464884c8fbb233c3ee47a3919e1e8a43ac8cf10e921464678850901f233c407417f915205fa438c8a9117121be4548870904b22a441248179152205a411c8bf10451eae45f87aa90bb23144374815918a20523ecc8c30fb11e3e461878e9037230c42e474f91a61d3a3efc8d10e9d1f76466874e8c2722843094589911e16223edc88d0b111f6644585888fa3224c2c447cd912216220ebc7dd03ad1eee3ed81d68f4b1f7c0eb47a38fb2075a0bfc7cd02fd044e3dd811281531e9405447978f4602a2009c79700251e3e3c7801286bb07f42a9856d10fe23243e88179034e231c37c872910fa233c40d82dd06b946d610c85b323694ac6029884086bb0e4c1ae435f87260d7a27cc55509f113d62aa84f48987155c26144c58aae131222fc55908bd11f61dd847c8ad7154c2b545678aa6159a2b4c5530ad13b862578ee087ab0ef41ea52938aba4a4a944c2092511193e1cd864e87a70ef41e941478aba051a2bbc55b0aed0ece1cc83b2a4b7088492d5161877a4582933c22324cd3b661cd8ed8a4cb0f0c932520f8bd2483a957c207245d47263bd91c8a47f184491f424181d60902902c3c12409481e1e09206a4271a7c90951db8782476a956c5b7045d469611291a4a38f0e4c8e351ed878247b28e0c3b72381469e02891a687a30ef41e8414d877a05328c8c39b232145a62a19168851b0e7c14644718ac211c2955c3c122c1142e2ae850a879b0ef41e6443f878210fa21cc3c1087110de1e08436a2cb08948b2446b8ac211aa234c56108d111be2b0846e865b0e741964331873a0cc2199c39d066512261e1848886e30e6c1b8436b87360daa1b4c39b06d109261108248848b0884122424b8442092a8b3c22322cd0afe11282be85870894161449187861242245c3c30915090e110824287f70efc1fd44d18abe1342267c55f099d13362af84cc86570e74195432f873a0cba163c225058d0b0611282c0858b08941624269844609a21fec3bf07f90fe61df83f887eb0efc1fa43f7877e0fda21dc3c1087510f61e0843c891f0f0c24744c98abe1322265c55f0995144e2ae85128a1f1574287450d8aba1432288c55d0a21414e1e090528ae7156c2b945718ab615c22bac55b0ae94a3e1df928ea4b30f0c92c519f8abe467a0e3c225038d46be1ce91aea32b08848ca52a980a64602953c173254b22043e3c8c10f8d4a8e3ce82490bbe108a123c5e9048d4a8602283c89023230440847ed8fda0a9a94fc25b06d14a760c281bca5371abc94cc3c9107a22ea94bc1bd030e151a94ac7c111750f562e383d4a527063c0a3529180d201d4211528f80ea17a41fe528d844a1c1437f82c6a51703ac073803087930ed41e452898aa61dec2b54fbd831a3ef2943c77b09c214bc096927523f249f2942c64d0cfd4a0e9418497096212b47bc5283a50612942508f7aa5073e6c25c90fea5032ccc50a833b162949fe38185430e7912361e1848ca4fb07ec1ba8179034d49ee2529100a4f3063c06f81f28faf20d43eb5269841249a293bc17d0dfa11d427a464f8e0a0daa2b7c5530add0f4e02683d28c9b193c32685a6a4eb154c0fe852f0ad53a0606781c49cf339e474081a1034639d2740ce8d033a3a0273cce871cf2067c75a527380d249c60258090a4df3e0488584992205)) (q (ReplayFast.packedGroup 6 0x92c0348c70a8bb4f44638545ba7a2317aa2cd3d118b14c7698e94351bf54c76693931d1bb5515e01c92f8a63b00e471f866388a2110c11585d30816017c3f087e90fc61e443d08793110e021c04285f303fe0364331931ca8ab0e6c1cf94538c4a02ec13454399aa20e741cf94390b160912a28c03905b608b2a27d37b0be9513601c803719a9512e00c8840a893165421d5447802a2102a1cd4391aa1511694a88c6a82b16b416e9414a88716c4a20d32b045950fe3cf822aa82b1a1ca0a543d8fc21fa43c787c1018604eaa1dc68d0fb150e61ce839f10820054121543780261fa2a1ac39d073e17a403a824aa8670e741cf918aa7e7010c172816727e550c630286e8a85f18648ed542d812650ae00f80d2a85305b404354278b864ac2a12c5b1008e125420693552359508e2e983daa84313ec8ed541f80d60feaa0ec37507062fc2a0dc5c928330134420541789f6151aa0ac4b10d5d504e2e49160a8231d643b386eaa81f170c1e6540d894a1abaa05c39b073a5026092869f058d501e30c863ca80b170c8b054038fce21c43555401914a18ba9ffc003000a096440482a8a7fb22ac33753fb8d2a0b025cec37517394fe63068f208f571eac3f253f78376457a9fac6930e721b0a54cca9b15320ddc55553f38272466c11653f18816174c02f83e0a7df17241e953ed80861efa9f5c4030ba63caa9f4c5dd07f54f9e08d814897132e24515833b173d4f9635793e390e21f9a9edc41b27b51efe09c87bf0fce46b29f0c6af27bf22f49eec7eb23594f6e2e183d2a7b31a4c93253d7941a0cec57f53d5873a0e641a653d38eb20e743b38399069a1baa9e8c39d073e4f3e0348242a79b191c33653cba7962e7c1bb8b8ea7970dec1c08be0901f203c41452e18ef2081497052f9a5f208aa34cc69d0d314f2637c872aa78f3d9485682f11f814f160218226835303140fc81a8a78717240a6533181ba4cc29c4c20701b24e242b753c1881a3caa9dfc0870f3e46b28c7c1f32752463a9dec7870dd94eee06f80e100614ee63c3926ea5774aec13d47f1842a1fc29dbc213232d4ed61039356a767081c2b7481d9022207296dc53d25b54ec63f587d0a75f16f41e452db86fa4b6a9d6d16b00620ab419753ab8a52148c61e44d182c21342980c203260144d60c081bca1db3c6c45790ed08a244d29d4c123023e07ca7a1d1331e86111488453a7a54a05ba9d2c5310a6614ac56d53a384020e043ba833d07514c2e3ba86f70a4a4c2a9d0c39b030a07ca9cfc18506dd4e7629684e124d14e6e32e80ef08dd21560ab8854a7330b249c382d0a72f014c0a452b784124ada37ec6fd25ad4e560c28ed8a6871f749a151e383f21edc3ea91e2a72745c407b5353830a4d4a9c8c25b06dd4d1e9a380f6a3f7154c26d815323f615ba9c7c26f06dd4e3602e823aa717012c049538988ba215e42b8882a38f0a7c8e3538782320afa9c2c161099d48863b992208a1b0f0c1e0850c90ab1b1c18c44c5898a21529c1c2c5065d4e0692780f8a6ff14440f287f4a5b705e437c92db03514df63eb872886bb14d41ae44f582f613d29bdc7930fb51ea642187a8a6f31e4c41c5377838a3ec40e19377020d4c461079310a49301ac9245377809602349a85375809605229b9c05107a94dc6386936f84c60dba997c39b265d4db602591e900613db686e8f6d097242ea9b5c04b26d347a40485367809a0f3a9b2c6390cfd4d8e1f4846aa6c3045c0a4535f888a431a98ed31d08b94d7643b887ea6b70eac0d493598faa20c29abc0d901ed4d5697c83c8a63f18b498f52b98f024ae29a9c25b24890d7e0bc835ea6a306040c1803086bf0df41af534f830e070a9a6d27f03824d2e3499252a69307cc193828ca68f45bc3dd534590ee214a9a1c8ab0cd94bf697e80f8a6830614922479b82fa1bf43cd533f8ea61d6c39f533d84d209ca99dc7050e7d4ce63ba837725c14cde31c91e0a66b1b443b7533388564cc6325845ca65f1c241b686998d321dba996c64b04a94cae2fa93298f261f8a993c831110a15ba992c06b01254c8e386836ea6431c0c29f873ea63f035c32391d2a59b0e0c966531da49e03da973c37d25cd4c6e06b80f6a63308f419893178ec60a3298ac5350ee615b2978c38325e14c4e126923286bf1be41af53118f1615d2987c5c923054c363ba930b87564c263959307911620aa262c86b09894c1604080f8a60708249595277a4ee19b2980c56f254a05d297fc051079d4b7e3bc92dea5fb1f1c3d952fb839a4b8297cc7eb107d03ee04084e501f645c42b752f78dfa10ac27b52f5a2d60cc2979c0dd08bd4bc60fd853525654bbe3878512863708c418d52ed8c6e169a975c0cd019200c2974c5510a214b9e0bc853503fa21fc8fb80c503514a8e32292a2a5cb035c97052e3809e034a970c3ab257603da96fd2bf25bb22cc33652db8e561f5e3eb88caa5b306a43e9c7d301ed4b5e0be84f6a5ab177c969c06923dd4886910856ca3c7478c0d452d18bbe47ba967c5c707994b363ba83aaa597061c28852c98bd20fea963c1e5020d4b160c8870f0a214b0e1f2846a8ce304b40d3466b8ce21d1c33552c183fa15b295fc1fb257b1de41d552bb8f6e20c295cc54524dd4ade3bd83aaa56b221440152b38ef60eac8e6856ca547036422e529fa2de03e294dc88d0cdd) (q (ReplayFast.packedGroup 6 0x4ec1e481951bd20b1c65886810d2a11ec26e8e689ae7502c17884b90152086c43d87e710e235ca6fbc4af0946392a6f6c049285937a600c802701a536c61cd839d05920b9416086951b61374e1ff80989b930e0c5914dc58792320e918847a98ff0d4c67880a91b9203cc636804728160b948d687e90fce1e844388dc51ba637a464184a3020231fa641ccd50152011c07982e5235a1fa43d08dc50f82320c09c4cd582123352641c10102d6320a6f4d40b097204046b38c7e9ba7011c17291ad0fd21f04a058cbf021a128c09c816b19853726636835319e23684a058d93008e07b43ac81df0ece13348cb8dc91cd2392c1788dd29b9312bc5ab8b5b09b628626dacdc910f5364e1cd839d0d2a0bdc1604c6d86a6502c14e8cad1bc2339c0218db51b2631b46e9d1ad1b931a1425293e498db03cc14e8db5008602a47068df305ee36748d687e90f4237140808c6c9b8b01740b380829b6b0b241788e0c9b2709c46f78db50086502c6f0839b073a46b43f487e70f8221c43578df30d2a0b1c00c80271b2606540694db784d6358a6c9c10d0276360624c8de48d5f129434291b086a7502c1cd839d211a0d4c08c93870d020b243578cad1bc208a43f388711b6a013c6f982711bde231424e91a91bd1093e11a824f0fb11abe1ce839b270e0b2402393df073a0e6c9c382c906a61a04846940b0d5e36026c8c39b073e4c72357d40b073a423408c8d9107364e1c16483530b3a1a043b081e70d5e364c2878e6f23b611047104d93809e46a26c8c04f1b22013c25084b32352393a6c8ce5d093646a47374d81997e334425086ae9ae738946b3c6850d5d35460248101012535061cd839f0c364c7269dc39f07320a6a69bc425230534ce0b581389a5b0d449ff4d23993e515465a4d1f8ba617ca68dc39f1a230e64686d1fd05353156021944d18a9342e349925081533544a1980a89a0316741344cd5821a32c61cd839d28160b1c34a8e5c8f9b0b9c8d6466380760f2437980848c93211c3e640a9a87202a4125c24b0b6216bc68d424b9bda16f469d40a9a8723544331824b015219249e894351c1237b4644840500be011c1ce839f04860914a2d801f0b2a17346c8839b073e09a46b991ad1b9a1f841a887f70f2248fc1ef8e1d08b610ea324cd51287202a4331824b0c9131c62ca863c8c933544a1a839d073e4f4412285cd18e235449e89439286a374c636840b0c9131c602391ad28be1f8c63887931457104479546fb860e0d4c17f46499aa250d4a1c8dd30ba6184e9958228885f1fac114435387360e74128c119058d02a63318a2b1a36092ca1a8d1f1a760e741cf80a927a23164121824528b6005400f80210b2a165c686839b073e09a4685821f00be100c2e983b504a220dc3c883df07c2116c25f843b24a2348c6968611287509461da88ad04a2350417d8cd5095e34ca128c4b3094212e469b8d2d19aa123c0a284fb0376348c2228c98815350d468f8d3b0c4e1d643b38d110dd61adca2c84030ba60ed401d805f1e5a4fac0b38895113a33543c888070f420be41ef83e1010a343468b80d9097e087c9298d2d0d1a04443ec82a90f1e1924128842f0df60d4c06080a90c252ec627d84889457198c5d8824b1a364f4ca1a8d1f1a76100c9e88dc518b23354699842302d228aa646d3d715f52ec65d893d2990f017c0434bb18cc6092ca1a8c871762010c331824b286a0ed46468e09196246b43f4883d115a12bc7014cb1a86a5172646cc8d08061014a304c8d8d463234658945f28c132c60858d67196248dc2578e62996305a47314bb18cc6092ca1a8db728ae01e465884051ace34040f68767099e108c7318bb109824d2c72a4d67808e3722658c0790d4632342e2824b286a0e6c70484111962359c6c98d8108465102658c26f28aa32c42228df6a8af50d4a30945728b951869e88c88a8af517c6db544186a22e3a6dbd435190f374c6f68c870ba600e46db4dc98ba636de205944084970b241258db71a3635f41698db49b6f0b249e98db70592092c6868dc519aa0b5468b4dc58b8a50d468f93d118b2017c01d8d3b0806174c0f68767099e34cc6c987391a6e129c1e488370f220f84260934b1a5936de1649461191a0b4c9e985c51b0236da6c9c39d073e364c3614dc1802a00840a44db7808e50d46e68db7080637149e88c6928ae0f2424a86c30d2637026c0c047286a1ce46e68db71b92100c6e284a70792515c9e88c68991b092ca1a8c8d1b22011c6c0822aa8c30b2435193d2a8b70e6c1ce839f28b6090aa2fc047235a36063f18c758f264faa331c39b073a0e7c63a8e370cc63604a2dc021058e364e2cb82449b030e741cf82428cc750d41ce839f1afa36046868d930486011c034866318c1092e1cd839d073e0b0415f85970042092a706c39b073a37cc9fd8d7c991b0e6c1ce8d8127f6383263acc751bda39c464684511991323664684431c394c760578268991b50d43b581f1073a0e7c122859508de47b263ad31d18ea321e9e88c6c98eb31d49e88c8c98eb110c63a9455190e1834a2d4c87888631d4a2f868d190d31d69e88c74990f0e741cf8243048a4f4400f859518fe10f427d844d190d517e22183b528be087c3ed8843286a0e741cf8243048a4f4402b801f0b2a31c463a843b0806116c443545fa86a0e741cf85cd0ba6) (ReplayFast.packedGroup 6 0x231c16482ef05d20b0c3cc884910ca227c23d847d097e13bc1fd843d189a174c205805f07be17cc4ae842b0fa218ac7fa4c4d9fd2112c7f1479986121e645ee8fab063a3efa5edc47b097e0fec7f248c78b1616a403f8685021a231c45a88bb10361f0423d91a3097e06745a283fb08163f12463c5a91acd01fe08683bb04320bc403f48bd8d0a2f6c9f08bdb1df6231c45e4c4b863a092245ec8bd0d5e3baa463cbdb021a1f0c4638ef498931c1439d4bdd8baa4e325edc2f105de3baa050c0a11e712e062e9840b0be9028608685a900660eec050901317020bac8704b81a026086476f807f80fe46b2050ced50b1e16342d4858b200204340198019002e00541dd821904564fcc3f087e910361e8403f82c905b20bac050805d00be2e041fd84bf08f213bc21e844b17b52e0684e9065170240925edd0a320d640a45c0c31d0585028640d917b0f2200cc00c8017002a0eec3c780a117020b0c1848bdb081643141fd84bf08f611e42c084ef047610f4814831d21452f6e06080849703005c00a906b087a10ec277845b08f212fc1fd9065110f102c443407f8fd21f0409c943d00fe2d125bfcf95229e16a47fe8b798d0a086417893e510f52dd691d92ac912705a444946c18eb61d4c360873a89a31b642684abb87ea0ff40358426904746b41c588230fc9276601f80391cf51eee130818d06d110b608882d3055210b48d6410f9942043c16482cd27aa32923cbc5bd008e08aa087cca70b7a011c8d687e10fee043c3cb8d230f760bec66184a7092a331c65f8693046a0e3a3ddc0470b7a46b43f087f7100e043c3cb8c9f28aa088c691917b01521d843ac81e70ece329418587bb054e1a043468cbf078649942888443199a171430d87390b4e18f42fd86f08f77088c054800b022208ec65f85cd0baa0f0c3498cc90b82169c221861b19991e5e1a8923f196a330c2538495198e32fc38dc6930e2f13ec932410f808e16f48d687e1076a02a41cd839d0e2e0d440878bd505f60c2c6524717993e348c221826d19991a263bd856c8a8b16f402391ac885b201c3f042a183f64d6a127c1110d1a11f207dc0fb1b7508d639c817f8b8a1b0a087c0a904360e6c1ce839f17162e4c5bc82a1049d03ee693835303be079c07d8cad194232540de80470b7a0b4c08591ad0fc21fa43f187eb100e1f043c9817f05fa0c1408782a90b021b9466193c11991043e0858235021e04ea1c7c443199908d61a88d23193e042c1da839d073e0e640d0837d06ea331c2218ccd0e722f745c082a10152086c1cd839f046905fe08583b51ae605fc2168351071e327a216c39b15f90e3e054821b07360e7c1cc82a106ea2dd411ac23504661f443c78609013a09a20bfcaa1021f12bc66140fb9a4e0d4c07d810f06a635f4169839b04d6364c6b1410f99ce010c6be82d3189a0bf41388def0b6e46b43f087e90fce1f943fb88070f8222946db8825066a042c054838f06a218340bf82a90546087412c871b0e2e1a2418a827904ee02943ef8b7f03ae07dc087425382d2021a0bfc10b01520e3c1a8860d043a0964154838907160a8c317827904ee0294344868b0ef2066c18a91de81f703ec1828d85008e16f416491ad0fca22943f388250fc2201c3fb87eb085a15140bf826b19b505fe1a8817f043a094c2c384f9801a0aa20bfc351076a09c4681860d02fe096400682a282ff02a411a8317062a09dc13c83511892086c1c7860d04b21f44052868b02fe18bc1c4838b0ef207ec8ef417f86a205fc1c38775015208d418b831504ee09e41a8923f19da312410d839b071e1834391871704b21f4467e87df014a1a3441381d719ee13e410284fb1576033c4ec417f87360e646e4410f86a220941c382010eea09ec418882903ae1f7408780a50dee05fa2a2c0470b7a0b248d687e1100e1fdc054810b095e15141a882a305520c5418b85870d16087412c827904ee02943dd879696ff0b241cd83991b9204ca3ddc39b071e0e6435e8b3116462844627871b0402477a3cbc2711cc9151613584af1add10b616485bd008e337c2a291ad02160b241da80a904360e3c1ce839f07321f843f487c10276066c0cb8d4106ea2f6c5bf8315054208d411987d90f1e182421680db1b221e5c62587ba9a830e6c59445458736151266fc39b1b62336c2a2c351165103ee1cd8d4101f6337c1698b9306a236d207dc5bd008e0e6c0ef81e707320bac5c98ba306ea0ddc8d68aa1178e1fa40e080cf0a8a1f0441e89c7178604f41e482050ef603ea6a0cd851b3a36d425184b9096a12bc6a08dcf088639926a0cd411aee35b46b885c527e9373e6b794551c2d36d666d8db1a8aa350467684431a053676169839b1b270d4457e4d8189f637a42474d7387360e741cc8b85170e0dd454b4cf181ae3356102933899630df45f1435386a6349a63fc2710e7531b68bd823886a7502c14e83530b7a16ec6f08e0d1be60b2417b82f91b3a339c0218cd5278a1fa43e08d81027205ac6f24353a8160e6c1ce835318da011c63f8cb1197e325408684a319e2334434a8d93058e32946d88019004246b43f487c1107a04e41e4816707fe024c6284cf198da0d4c63f8cb1192a0bc4a058cbf0152086c6da4cb199e235cc65882eb1b62364c6e74cb1a81637dc66a804707360e748d687e10fd2206c3e0883d0272)))) (q (q (ReplayFast.packedGroup 6 0x504c64e4e5b83761522700cd7119e935a66c1928f1a8d353e3b285ed0eae1bc26a4c55f0ac2355c9478e009a8b157c2b083f5244a0ffc02b808698bb157c2b08c73251e317264bc55d0ac2110c9038d4e8b0b157c2b08583a51e3522137cc970c5233d41178e3b0aba17342c285830baa174c6928d61193a50bc6a78d691a9a351c912805700d6317401c94510fc209bc6a280a70f1e04446b88d569ad338ec2af8561251e09bc2e98d8305b61574a178d4f0b0215fc6b480a71b720d4412c93ff0fee1f8443c4c9d8abe158464e4dd785ea46226e5d43f010d325e67a82f5023208bc6c78c97272e32ba6c7c2f5023234e602781489a4b157c2b08e848c5333d4117855d0c52326ca1792a91c06349468e84411a7118a667a8e871bae18a4701875f03d2372c1698f2b1b1d18a667a822f0c51375e7438e3b0b6233d4117855d1c46396ca178fab1dd6375c023849b1f8b4be41e44fab9ae21d7c0f48dc305a6362c795d38f1cc93bae71184411bbd3b7e08080909d1f3a3c16682df1af53a3e6cd82d31af13a1e67a8e872552377a743c22f1c76157464b942f008e16c48d687e30f2617d46a78e030882356a739c05d277d396e64b8cae9c474aa467a4dd5863a0b026cac55d0ac2481a6baccf9196633826b2c4070806379a66ec20722e518a664b8df3195d08be1178cfd045e359466e45ef8c5217ba682c0351e59337669f822f1c76375466e8d751a0a33bc6ca8d711cb533be2af85610baa174c6774d958aba158410c85b11c46365430484369c4700fc2d88e0b8fc208aa6cac3bb0fee1f64790868d0d0a0d3c6ca8e651ce5379602e88cc9aeb08bc6b2c4511b92377a66ec22f1bca375466e8de51aea37942ae8561086e163495884511ac9375667e822e9aff0b240a4422f845e390c2258e149aef012c92e81489abf175402e823899df382c9478d5e845f33bc6ea822f1be63a1a117cd710ab615746bb8df3045e388c2228df4845f3a3c71d85b104323b7c6f98dd71bc6352c6bf83b90d1a0b6c11787e10fb218441368d649dbf37cc71d8db71cde09b474382190b623b7c3f08e8f1bae37d46f18d4b1aca0ee434286110fb13b7e01f8e918b6208aa747c4451c293a1e68e84451a493a162ea85d31ceb34249478d209cdf1a5417c82349cdb08243bd827b239a4a226eacdd519dd37e610392209bab07840f480bf037a156c2ae854899df37546774deb8abe15842ea85d319b24a3c6754dd59bd6112470a4d4f8abe15842ea85d31a9e4a3c6fc4d4b8abe15842ea85d31a964a3c6ea4e059ae2378a6acc55f0ac235649478e049c37012c707c069012d35862af85611ac24a3c7074e0782320b126f5ce1b1c0e37cc6f54e07889639b26adc55f0ac217542e98d5b251e381a6f5c4451bd533fe92a866c99df33fc2248cee845f16c41174e6986a248fa732c69502320be41624e63a462093a6a0d4130ab607840f4855d2552350272ac4e11849393e59b833b1631392e03185d707bd3886346847a9c3b1a146d891a29c1301441ea8e089c2f054c10184db0ee63836953856a9c131d7c3ab855b0aba1cec2a34df78abe15846fb4e038ab615746bb4df780d6105c1fb4df38b8e4ac26f7c59d092137962ae85610176189421f4de18d2a0b126e7d4130e7537262ae8561087210dc00b858d10811c9e98387269b6f157c2ae8cb29b6b1af439e4db1a52a1ac26cec0dd2659364e0fe8d919ada15b26c2c4e910ba20e26bec7790c8a08146b1cd6304f535be3bb92af1adb49543374d63a53620ba676d43f0115339e24a8d711981332e20e8096992f332c67685af1ac6325c0228d6d19cd358e6b18d6f0ab607840f4855d0136070c6bbc7390a8d35be6b88cc1199633b42d78cd31ade12846734d718abe15746814d639ac635be0238c9a99cf0f2467388389ac70b246b18cca9adb12e42518cd31982359e34992589ac716bc64d91ad0fc6339e3c98ce69a8306f42a44d038236122a659c3c324253276659928f193933f62ae856119ef186421b4ced8abe15841ff84110806314c659806b07ed339e2d7855f0ac24fac659928f193a17542fa83ff08220fdc0358c5299bf14f406281f90ee20e0c97d935a99b72b6c28d8ad4998f1c3c0c8836e99870e0c1be8a3e997f01d49644c9f8f0a1bc264ac1d9258d313e0318238989b177c6254bdb8bba0fe23dec13b08fa206c3de4b7f8f0a1ba45bcc7630cfd2576175819d118f46748d648bd8c3210ea45dd22d0d51227e10c887a910f189421e407fa65208aa009c051009a014c2e485c70796170c03f801290c709fc8f7407f806601fc2528499228901fe7cb8f990b5201fc7a947d18a8e061c2a8421f8a8e1544061c1870a2501fe342822b0fce21c47b582ed0e3e1aaa009c033002e00545bf801300fe3b947cb858d0b52162c7a98f990186112c7c240c38d0a08ac3f0881b0f2210f421d84ef08b611f423b800b097e0fec4438f8281430b6c7ae407f9d1e3a147488e750d0a01fc95687e710e22314743407f85da3a1a009c5a90066006400b80150142004c5bc8e9880271a142d488bd00fe004c17893e080271a1408685a90b160eec7db821f05ba1f443e0886323462f6c02f80c3002521262e9840b00be0f7a3e8c8bb1acd1e6617786af033a22ec3e091a280ff162c2d4807f0d0a04342c7858d0776) (ReplayFast.packedGroup 6 0x17549e04fab8a3a4eaa795c0dd26653bae0be92f69d73081498d4e87840e4aca4ecc04713b139d60fd92cc9ccf07f498a48ad876a22b24a7c55d22d124362e985d52045240e7338903129e0dd4486490386ee0e0c4814e679292256c1be89049073129441c4e61881e12bc1e44e5b8b72103c1e44e5389f610f2726c20b26ed388e36c93849c4317642ed876e90c7177c4314e1d8b86053270cc25b198d38262a0931090af15b442b845e9bef061c2874c2380e60fda60fc6150b7e169a53dc5e107f1279e03781f29307260c26f84e5130d260e4c184e113cd29865308c23187a138c53d4a619bee307c2708a609bef137c2728a709bc7082c07081f29b8b37dc6e28de3081643e26e2cdc51d7937de6fb8dc51d7137de6f190e49bd70d1c1224de788063f92050c0a105b20bc483b40a181423e626f1c411080a446a6e2ced108063b0a656cb0b1602137c582410f821e32b26d4c6990589360e2b080e503e53596100817291f308841df85e923e523de47b88f90b4d35860fd8205040225da6accd59089a110c8654d59a17a111c85b4d5589c214bc7d04a4f9aaa35645d1812b149d3566098812d145135564fc8a9b025e2b126a7c37306ea2a9a551c37306ea2a8a6a6c6250176150c21e4d4b8caa169a6a4c0d727264aba1c8c77b0721351606c864508bd33be05c85030879339e3be86e8999714649574cc1841a4792641c499096212bc6a58df49173134c45c935d0ad131d6245858f289520e602182f11c390a9e34382a689db0bc416e8d0e83c3100c9504129825213b40f08cc51a8239842248e1919fa114c73341e182520784314cd411c6907863df84ed0bda1f0c24984c10a2a157c0f081e90c522b4c0df81271a8918a624984c10ab6157c314851d18611f0e6b38e288c53157c2ae84c1092630ba276d41302531efc2ae85610bda35946a48129045e18a42768cc51cce110c9038e1889db13b42f6812919ea35c41178d490b5e1efc6b287c31946330464d8ce70d1a044426080471b891f0e27685ed025233d46b887bf1a920f5c20e8cf50f7e35946aa83b71c361f0c6878d31199613043468111092a320a3e1ccf50b5e011c3e18c7510711f0e2ad855d0792396c3e14ccb98b634c424a88ac8f8712542538e5289db04a467a8d55211a0c746a741299a9216bc3df8d651aaa33bc02283c9107e1f0c3f58ccb1b0635346db84ed021a356469881290459356e17b82c289db36dc67785af008a0f2441d886f0f7e48dc6ad82eb09da370a6adc4ed1a6135363df8d83199635246778d650b5e01141e4883b10de353491b8d6119de1efc16c8da89a9b04246a68d5a9b53359c2768d8a9ac31efc6c18d4919de35942d78045079220dc40d8d0f0216359c6b04d83999633bc6a485af0f7e35946c18d8d021648dc16c8d349b07332c6a48cef0f7e35942d78db71c9a34d408692371ad30bac6e34d6185b234c42608e209ab704340858d8a9ab304f409a82c90212042c6a68d8b1a621a5416182e5063a36a26a6c55f0aba1a4c2484ccb9aaa35343df83d70abe15742f68d590d26124400c8069199535666ac8e4d021a35346a48d55008a33bc2d78583198a34d44ae8dc69ab333bc3df8d6507ae17b420e855b0abe35626a6ccef0f7e35941eb855b0abe17b42118d4d1c5e356660c84db183535363df83d70bda108c6778d6514b535266a48d4b9ace378a6a4cd490f7e379c2608cef1aca157c60c87bf07ae17b420e4d499bce1efc2f6822f19ea32bc68e8d711bc613042d88de70f7e35946aa83d70ab6157c2f6858318de108c01c8c211832138479648c78086231a66dccdb15ad35161178cbc9a6f0b948d64d339a66343c1758d7a9a670b6416a8d188b0701242c14d2580020f22448d4131c111fb608586870fda505243dc21910f648a44484cef9c5e12c424c8e291ace392264ec55f0ac239d264bc0391d21202e50e8a1b09a628623dfcdff0ac2157c9478d548b0b043424c8d328b0701a476f426f8baa174c4058d4d0b061efc1378d2505a61612405c5d50ba6160c3df826f0abe15849478d2505a636e22c1c7570eca17b437887570eca17b4374880b04de1a542c182eb1a49160e2ea85d304de0b242e6855f0ac2160c6a68c5d863a0b0c0108c4a9017174c2ea85ed045e33d464e8119009e35fc13747bf8abe15846b4426f8ba617541378d5888fb0084124426f8eca17b43ab86e90ba617541378d671a9109be6b0855b0abe11f41378bc309b62efa137c26f1ac21efc69285d50ba6317420985c91ac215e42e685ed007246b43f487c10f42021c6a2800b027233d40298d368f7f353c2e985d50b0217346fb8d4d24b601a462583091b06349408882a710161f047118139808604e223ec26f1ac2353c2e985d50af20bec6928deb008604343df804302d231746fb804d1a9a36e4034895d0122040464e426f9a9610346b08d4f0ba617542bc85810bda3a1c6ad847d045e09bc64e8c9719dd11f62bc85810ab604340229237079220dc41f881b0f8611ec23e813b09b62f0c35e93aa9d0f156c2ae8e87021a011491b83c9106e20fc40d87c308f604ec26d819517861af42a54e87845e33d464e8e8585f638060dd809a9ac3174c2ea8e011ac2359c7428d49092a352a700c5d30baa125c2588e011a913a162e985d50bda359c6a48499045e)) (q (ReplayFast.packedGroup 6 0x510aa66c04f28d5532e34286b0a9931764a63c5bf0c0d531659783751525530e0168225298305141824a5f9842135c52f54af86ea52baa5fcb3d15220dd45964d918eee3642a5ec65523b62b2aa5dc6bd19cd52e675890d3082242e28ddc05d23754cce02e9332a96f1d543b1949ea66716dc8ddc039237646b28f8c46123e129ee53d93330042123aa5ac6850d55521e34f9486a9171eac113502380be0174811543da91650f2a59c75d0eaa1cfaa58c7771ad952be0bc82a0a8b7152439f535d827e4d72a1ed45b287952b69d4848aa6671d8c2f09333289523ee10088fa9d8b1dac3b48ec4a9573e742508f7ca9531de413d54a78ef219b292ad2550cd54c9e99391c8a94b04640a252778eee49da6aac12d1aa9528e104877b0ade473495b54a18d7a1baaa4fc6bd0dd919a63bc866911664af2a4ec1db03d6041aa4dc3bf077a107aa45d45b040207ec5025475a8ea0ddc1c18abca8eb2fdc1ba8ae4a5d3096c9cf481f858e0c1215ac75d0ec600c4a4586b9056a0c1408d86a086bf399c40f835ea4b3062c97451f9888a427a878c5e124b143b63b587690c3e09a4a3a80b303e53c6e10391f8915f3c6c87688af08a6113c87851f9818a14cc8fc5499a37a1342031c063047519c629d8670a92f18b49e44acd86f20dec56654958092034a0d6c12b0359524e1758f98a92308040fb8996a91f185431e548d9ec2413c16c8fbea9171854a44c63b0b4d1c964458724a90f0494247542d855650b41b650e7a1ce465a1f1c06307c552160248092a9071d743aa873aa90346f48cf547f803600a4069542b802a50aaa26cecd289a4292a3ec13f037951ee1bc8be0855f1ae415782fea8f31dac3b4811d20a151de13080bca8eb02dca2c54738b36168432f4bab877e2eaaa38cac917ce0df460b546fa0ee0b4c800546d9f8e415416d90d6a8d7046c0a254699e2e432422290baa8cf0ddc55a54658bc20ff25f4c69505852eae1e0938d159703942354abf957e2eac5f483791595518e0708076a8c3017c466545f807246ec113545d9d9a445c2059140a8b708240fe820313f1516630f8268a8af3b3487a8405222d514676690f508224502a26c1671f21512e2f083f4a8833e5c2218f76a87f450c891844321e94c6e996931a95830dcc1bf8381158150f652a81f715914f162db8cec9737448c87a8441227d06b61bf93c526b206b255fcabf15520dd45cd4abf86fe0dcc55f538d8b324e32a1dc61d087502b605680ab03e550e603783f8a86b49549505433940a04c451a542f85563b64a16c1e3065d50560b0931d066550060138144a7ff4c7418253f580ce058a9f9c12d1609432e15990ca95772aec20e4e0d8ee638329ebc5d90c0d4f4e08c93f6a78b07ec1bf83a8a783331c2a453bf8b2e167432f53ab83b613329c7c32f065a05748f753858eba1d8c15c93850665117e29d845ea71b167c32f4e0d84061384097852d1c194e160f18370a6ef0884112832ca6bb1dac3b481b102824eec0f9535b807246ec64b4d4b8cb2352a952c2b306d905c69528170a68b02fc0d2519d82a2080c19c919ca673013c0a25333899a13240af83f8a65b0f0c1df84c8a63b08941e1869f0b4d4c6e8b684cea593133c96484c8a62b450487a8403222d4a9e77593451e551f5e0978a8c87b3080c0a892a682af03740ab83d888bf1ca43eb81a687b30f64363845e918f043446341ab825a06aa965c54325954c46013802101e14a9e9538568a60f0aac8d752fb82c20cca261c15709854be697d92f915514bee095812d17894be60978ad8a5ef1d543b186e8a5cb080c0ff89b4814302848008f5305ba3eda423c06b08d513164238c4e88bf131422f52cd8416360a964c15b091d4b1e288850b03164942959c7770add05ce0a88172a5431ddc2b3529b9d323f542088ffc9867136c6195295822e058a944c76b0ed21d8c199836103e533b601c8ceca4b30f9432f5051824207ca784d0511e223c1c2218f0887c7175c1f1523b8322062424752378072325c205805f237548c60b0833098db31b43f052298042024a912c4e527654486a0087e481eb45c407a4c4f8bae313a873c1db099d3b76204911a9d8b4ea424741c983923b7476284011d8107260e490e7081244220e4c405081e44820d5c1ab039206b21aec77306b9484e0388248a3f7287c59f833b163d46c68de8332a3532c0450a812b151145a650f8b5d09c22dba806cff91faa103c74c4ff5a2d23fd47ef84412019468e03a91ee9d2f01c474b517d802e007c04b4fd180d2019c1994e9ba2fa08e2423c7f3108e470274bc32304913a5674d8fd11d2a100474b4fd18812103c7e84fe78896117274dce9b1fb210147f3519d82564a9c2b75189825e05ca8b9c119058545a68b48fdb088e3f4a8b4c443089a3fc2870c41900d62f6a865c18506d9199e441888d0ccd0a2e145865ea18b082c0de4045808a12e434391d0a14701ac1fc509d8d0e042c154506b8b1e162c18e8c4b00420b1a3a1c2210e8510b6346842c96eb00fc5ba5065840647ea087c353021d22e628b88b88d5f0bbc357495d807e25723ccc5b30f3140a62d7945ea04b0814972435d86f60d72469d3d111a502d61cf80b49cb712b472d4c1f8bb2307a6a4c2071a91404e01f822a9a6f010c69b41e18b5e07823f6c2dd0fd93fa617d93d49fc7) (q (ReplayFast.packedGroup 6 0x51e29f8146831f063caca55578092555aad6c5c50c7956ae1a48cc0ab530d143c655a7908247aaad2c1910e1e0db2ad1c8cb10660eaa0d6c33d035956862ee941eab3f1b348e1559d883a5064212559b83b606f29bec53b26fa19c2accc5c9079955d61e085c52ae9565e20a83ccaa4b1d543a99524ab2b062c01855938d9a1322ac8c4cb099207ac3b1846ea757082c90d5309874e1b349d543a9a6120ea2ac7d3590751563636684ccab1707741d352ef83224bbaac4c7070e16169aac3c5bb093a1c8417694caab0b1c0c39e558381ca11baac0c0b9087955fe00d802d0289500600b94008da3176c36885a6aafb1dfc39d557b84fe468aabcc291234555de0f184cc8a17185c30c850aaaeb18642d355738cea1dba308c03f10f1029e2ac8555014e184421855718f024edaab7c6610be155b63c08570aad70ffc97f55698f0a19faab3c7852acb1b34374556380420512a1cc04d082e4c92231c4632871558620b83ceaabf005c048555d8aaa155c3428476aab704046f65559975605126a8c06b1aa1555e0588030aaab155c2a98169093213a4aa5881b10d9554e08080d2aaa321bc422554f815602c43fa54238ab2155ca11554d90de13a2aa5c5550aae043423c5549823600c2aa3c78b0ae155163c591ceaa87017c1ee55418fd6325aa9fc71f0b6618ba96ec0dd25b954f635a86bb1a9554ee1ce86cf0edd4bb631992ec910f02ec44353e180ea4f82a9cc6010bf6169aa9bc9a3010228329f0c5e907f13e9e36a84ce9f1f16ec9f04f7f9f4e3dfc2208f8e8d2f1a6c34b876eaa6b177c124468f8d221a3c3b755338e1a18941b755318c0a19faa97c13f02824a2a1d2d1f710560e92993c209264d54b636586c90b4d522631a9488aa571e241a58cc0aa53191433652bb840a4aeaa93c6cf02c248c42668333068e46f2a92c3e5238607ac23752bba57603e2a91c7cb2951547e2ff951eaa431c0c37f875b19ce1aec96483eb23e54ece3bb93b2aa3f180c8f94db18d6a339a243c4c700e60fea045c6cd099d022624385128003022c0008088875b16e41d686871b6154763c38570aa37170c8c155198b2a1674247802107f1545e30c843eaa2b17943b75331a7964cc2a89c5c723055446110828caa1f12d47d2550d80de0fdaa85c37b07022f8aa84c20507554cc65ff837317d52006323866d100209f296ec64b26624b7413e5507a57603da8cdc043235a466c09955058d261222a81c645027954061fa83fb00de1fd2a7fc1dd03ca033c862947d02824eeaa7ec053079d53ee3108436a3630584711919f234646c2a7cc6010bf647caa7bcd9d26624b7642c8802825304a471d43a78f0e465a09ec77925ba0e9a09bc13d000a04daa7acbc51746271c6be8bb6a9e7177420c8606a9e3185c9115437a86e089a6c9c7771b2553be1bb8a84a9bf1f448628550a22f0efc88b54dd964a2a241ba8b32a8eb2a1c5a0837d164551c6a3a9470a99b12e42a24e61806e398241cc5bb10711abe2d986ae8f3300f43cc54c984c25372145c61f051540462de9010a98b06eca66549183fe5242979c64b25e5396e01d8e5aa98700e411654b18b6e404aa39c787276d432e38490caa5971c0c96552318db248c28d1c5e92345463e1df918ea6930e7c9a452b3a9624acaa0ac6732991445e2f085a69c9742ac7858451211d038e07194b69b6b441479f8445225d05c610181709867113c78540e38532038a5d5c0190042025a071c75d0eaa038ca6248d38bb2170c30347ad8c3a10da3d4d415233d038e0718763299252ea3d3c7a721ca101c87c47a7881a100488d4769a1ea113c79840238036008c04b44599e62448c22290f4856b176432f40e38f521d7407187550ed251cc1a388d3083217642f68db50a2a02349db83ff0c2a189c16480f30ed630cc32e80e515962eac21482b5032a082c067854320a607cc21e947d02c6027425f91690cd622c4427845508b2010406387a70f5a1e443f482271f5a47047f24c338c2a30ca3d4c75d01c61d543b49473068e234c20c85d91b6a4edc1ff861501e60a445d5865f08b62b2c15a8195019e150c21e809d222e3cc47fc902d1c9600fc3d480c6856b1ce4071808f2986038c047808d29be0ad26dac7550eba36d2a76c8c9250612bc24a8f9e94df29bc61d54eb9e6a111489354e9809a0f52a73c5c707a5539603494d2a9c7110479350b78a4e14cc61b5039a07242dc43d8f68a9c311aca6fc4330a9153760c6836ea22b44ec88a840b1d95038e14c80e30eaa4edaa6dc21324352cae0bd8179165533fe3bb8cff254152fe1ba8a4698670a4432f4a6f986629bc53bc4d314ed30ce2708c32a4c31ddc930866c916722cca5440e381c652da63fc2ab0c9d038e19a829518fe1d743aa863f28e617b4372873b0e7a189c28a826d192a038c1b7943d297e0e443338b3ea97f2cf45b794bf0cd1536626b8b628ccf1ddc333856ca98b1af439d54738ec652ea9c6d4c5167d0a2e2f1828aa6bb2ccc1c88b4a81c7082ca4e8c95020e486c86281c301c64e34a39935ca6ab4af4459c8b3294d455e24c84ab22ad3e7625884a9092e3e72949d293117915162a285bd008e4d5263fc6bd0eba1d5463f54d7860e529417f54d5860e0c7418250118b6a16bc80851118b6216dc2de9110a9a7178c8f754d19ffe110c7f554cf8baa) (ReplayFast.packedGroup 6 0x3fe42a2912d238e0f0cb2c81bb227d5966017801d02890f0e1e1913709463e42a4dc4432935595e2258f1eacab0ef487a4f298882113c794549b88a23ca2490c3bd077e515c490486785560cb4195875b10cd2486a4d89209c2f146c70b51d185b64742896c3c10786110424d912caca746e41e4549f8eb61d4437645d78efa527a031c5d700c559461de83c32506442cb27cfa509464552b26c75b0e75592e0f181492189592628c92a695970efc1e08acaac8f035cb22c20701ed4e4e10393930ad9590e1039260864b0c94124530189b64c02b20c1d923c958fe1039276ac7b08341d9563ba29243dcb1cc443224958de1a5878ca5cf191493b4e67a5ce399a22fc1310d4e117a996c6cd265933760628cdcac6b19741df83c101de11c2b19c1dd051958c68a991050942456a286c1870a1958be26d962f0d9a2592b17c4db265a25928b1c0ef22c558b615595c8ac571df439e4fb985da3ee2b14c69b0911589e3029566973b18b49304a9987062a62560ca9915822e72b12d0ad20020b7c86b45058ede141423d56238e6e1cc43b756218d7e1bbaa3bc18d28ed587e87a914509723e429e4c37727912b5628c85330a562b5270fc451088a387a910c53503fa4882b0ec5e50d9a507ab0dc5310a562d7ab0cc33d06722c4ab0bc6150c2e1dba7e2c5bd1f891ea61f586d90f51585634986c2ac2745147c891231ff221ec8215611a1a242e42278f14ac1f1b3cb06c77d0de1172e35f85caac1706ec9dc560990aa04948cf56078886427aaf3c787242d310e2708c42abb30b942578544a223056cac650778d26123a808c7630eaa1bc27efc0e920ed3f7688890111fbe16ac7ee55cf8d6a1aec2d355978a261234ae44fc5808e3f127b9c7892bcd3db652c837b147d3da67b695971ed212b47b95597895e12c485f554d82b613327a2c78318913cf67c084a91ef93cee79e8f3b09423d12a7dc7932b8550a62f286cd07f94beeaec8f34a5334a643585259a4b2153206fc0e501be10ea242c3bf07d6056c26684850b4d4ab62219142a38f471c891522d819650028e3c4451e6113e61a884f904b141de21a87f4a0e31ce4ad6506da8e60242009c3cf00260f322fec5fd08393a860fe851d0ad9215636c92fa903b13eca43429f86f60a7c8e3881d10a9257602e9428908b573c94747db875e0a6a008c45100224172354d24b0be917be3108501087911ee34b848e87c3553442241358a0253ea008c1351d42257409a844b08a60ffc8388f5d20ce4ac495494270b52163c83b90730e2e41b483784c10ba60edc24b868508f6004400583e1108a1e444218871112a1f6c2f786a892bb114c22581351d4225742d583ff20e23d7483392b12552163c83b906f1f6e52c43f387e310e21e4c2fc862d230a125c38b906c9d4353f47ae495da0e6105483148bb8d0a3e3a23dc6850ba616cc260847b10be206c3c988b5117504d6225845312ba006401388410b1a04d4239922c94d30bc45ba413592ba006442085c3079e0ffc7508fb720de41b48398169093204d24aed59714d23edc83685b7021a257482a4a69ac0e29a422592acac0f114c8385597a0de29a42258453093241b483892ad9d4a419a534c44b08a616742c78841002e41bc5348499245b41c48338e5320d929a62c78841002e1674750844b08a605a4916907120e6419cacb8e530876418c8369591098229a2916cea102d2163c1e683ff1f6e04d62d5803d192e1fa467687c10f420314043800b02693a86093844b08a63a84b038ea307fe4f6c02684171f6e41cc83191810b6e174c0509077255a1f9c3f188710f2648b435956079d4601348379181096241da753c6931d4b13ec2474ea1879a4d9c1e7858d1d4e3a8400b80131ca63a92b02c375257d5266a4c91ae959b16342ce86c295670ffc1e64a9995322b045668ab2ac0703cc14d504f853e413a99ac55f2669580634c82c6abff163c31e55fd850a47ba3dec10d12ba0bac2be87bcaa93012caa455fb872a05443d2486783c60db225ec56b097a219c43f55f98eea05ec29482a0abef03649705381840a03649c08d44a54b1c2495255f58e0a1ed2a4bc771292d198e2d784110cc557ce2c585970d8557c63c48cc0a4ab495495755ab8f1256aaaf7c1870a86478413881c2abdb1a1c1a882a4abd70d2caf4c6bd0ddd579e1a495e58d9e1bc22b7c4e50add35b632387771ada4ecaaf1c4fd091157862ca859d058a4e3aaeed5dd1e7135666ac90d4abbf16c4114522ba4563faaaeed0fd08a24542aecd5d921f1576e30c843c821f043c64c5295a52a07ca708c4451c2147e678591f9211d5766228914cabaf11447ff4f3d892a12b479e47ab807e46b43d580c6abab450c891844b1e61574e2d085930c79574644391eaaa23088ca8855cfa33e1e72ae6c61904e5572e71191a3246141461ce815920a25726367832eab8f0ab419555c5a6a206f2ae1c5d50be557061cd839d05ea0afa325c201040a262a0abc64b02ad56fea44873aaabf007caaf53df8b764f7ca6555bd8b8e501a74dd5bd0af615e474d8256ab7b08ac63687e10afe1fdc12b4b818b62325c9948b8098db31b411555bba5f2287a8e6d3b3239a52a227ac52309e956e606b9346ab6f0d2c8f255b5873e196c3b755b38416033c0e155b18bba0fd2ad7c541277156563c0853f0ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x24f448e49498446237c0c8493d91b224f41ba88fe927b24b4498cfa311fd240e111964f0321237e31c885a91b3089411181910c9e2462395c82f111a20c43db80290446529c4918eb88a4b0dcc19b904e832324f448e8191127a00a413a85930b42088c292829b0c7a09cc067890328ae4352292c1910a4a0a6411189311232252446b87752cae20ac445872b04e6189c9e484491e291cae46b8029017e4092292c191127a258c395891d129224c448c85250b261684111829911b223fa292c93d005209d414d88ff0df21dd4704892b11ae54242928831104e4b5a395c1910e56252446f48d9819e23624a4c93106ee246247dc4e11cd9237e49e891c8e57258c0c8893d0e56256c482894912ae14c449e895b0ee61be411188fb04e6189c49e895b2ba60a646fc88de91f700a405f80cf11be035c9c9472b92621dd447d882b11161cac298892c91f70eac95b88fa8e571dd44b181910052088c66a872b0c4e09cc05f9303129624240678cf111c9335637c93031295258e498893d032206544818919127a247429e8e751056222c3ba817904464f2449182a0832324c4112822306d2061449e8963032125d63468d2d0859258e48e838311fd064649e822504460da40c2836b0dea064448e892b11fe07ec29495f912464c3249ec29512792566106934e927b0a5c90e892d0052088c46b892f1262081c32385311a924984491c627121f02fc13948dd90b24bca46cc63d04e5216ea3f82728f7324f41add52b044a0d2cabf82fc86b30cd411286bd05fd00a648780290522235a18bc395044a0884111905520760c5c80d40298052243c147891c805300a4103890f2caa23741ac930306b6248a1acc90f11b203641ac890f005223741ba83770c8a24c447f895908ba216c42887b910fa22ac9da92af08a659424acc429259610ac49548dd852624ba1acc359121d2366b2a892286b757dc22988d886b3237448c4029805224b218bc35906b60c5418b91de920f036495d48e784124982470c20529512376112822306d20dac0f2875d2a2100a64878293051e0a44b2a82250b26168411180290c4e18f432792b912b2238447f80c511ce237c46e864506ea4b7a470c8e1018a241a4acc627044a088c2c985a10c7a193c49788d7123a23fc48c837525c100a614782912caa00a405f947f21224ae48e988e712c625644a6897501b233528e9c0bf2caa24c48e986451245474e31687711246235c48e80d9040a474a014d6550b4200a421d85932b4d596610288d8a5c3081497080d526aa18fca88565786ee5422ad3c01b2b4d5956077865d2a21594632294a6ac9f18e4139829928fd42be37c930ca0b3437c7e682db20b142461128223005d3e8e299930286570d241128221065a0cac3a98964832306447d14f67844a088c32746578cae0a327b1d0a51ece125424c8f629ecf42bc7b384af212159064b686ef0d9e0d32b1ac01d29f248e2b17c75b0ea659041b655538cba50ea152c23b0b020a92942c01d0f0a181494248fd89b623f2a91c1bb294302c4971549b8baa16c42fa5457925e18b449852838d9617aa464d283119253b4b27532da8ae4c9e996932708023b0aa18c01d0e121c34a9c53b185b63e3a996cebd264f102420790e4a20312b424b9100a56b12a425384932205498e291853b0a5e31127d2cf1521a2067c7b54fa3844a088c38783709e873d0c1c0837f15b53d0e5e3838315411ef60ce87bc9ac71de46b14d658b7e18f2565cc9503792b0610095231ac925ce95a856892df14ac1c8496d8f0a50c24b5c77b264d130e36384c2902b20541a142118f1208448f249678efa52824b2c1db23c9205640a87e292c31d7439e495f8d0a12847c7493f8c5a33fa2b5c6cf06610ef63b9856a803b0ef400e493b8a5a39b249ac75b0e7924ce10094a8924f3cec78e44c388ea130a490d05b066523f60a98d6491ef0aac17e48f583b20dba392c72510fd23be24c910091b319149aa48bb89263de22d1c3832bf103d634680f48b3f093413945918ef219ba1dec591077a23622ccc1fd0b310ef62c883bd0b3e23bc26a88f48b3f135c26e895e8b3319143334591a65a22ec4b689650b4616442cf859911ee138c4b083bda8e60ef245dc9650b4616442cf85991175203e407831891b323644b5962f11e9236626984d711f922ee27088f6901300fc45d43bf818a35221dec3bd077e498c20f450d8d9e1bb223fc1fb02f6069a1e1c6f70eea1ca21e0c1e90edd0aa617d814882971b3c19640f582220d441548809247d00be0c283688057155c2aa847e804b08642db860b276246b200ec02b07fe2484012801d012d00ae015802f227e143407a85190a56259a07ac50d01ea4ee44b9852512dd03d628692b912de147c493402f805e02fc01583c3124201e428a81bb0782033c46c893301ea24fc95c814b127503d610380f50ad124ce06c8acb126a58d449943c1805e00ac0dd8ff90786168c1de83c1219e0bac5608f7b1f12110c11a8fa28297168c2c886c32ca100be1de83c108b100ae0158ff9078600bc00e814b2ca224ec794d0cf15830bb41758fa480570f0c2d183bd078200ac6da82351e3d00ae490802b003a554a54cca9915813c7e7a1949b2cae43aa6dacdb51e5243ac2248f1ea25b48742a54acb81ae037446c8acb12690f0eb2a82c90782) (ReplayFast.packedGroup 6 0x333e6678dd105a6365a990c5df0c0d4c7e2048c7c92eb0d444ba4def9bde10fa979c55f0ac256c26f8c4c1238135ee01f8f8e999f0b6c1768d7a89db15742af84ed1966333c67c4dc98d0a1a1c6988db71a1d0eb616e83ac99c34bcc5674c6782d205ac6334ccf9cbe0bc469844ed89da341c66b82db19c113b62768d9705b2350a657ccaf1c2a11046ef8ccf195e38542249373197932be67e8cae8f7f017402f87be999f32bc72184471c2932be2ae8561240e37246678df108a632ba667c44d089e333a980c48f0d261bfc39e52f58a620e42979d4671585330e66189f706ee27e2976c3452c5e50b4197875112c94bae3c489652b914b8633d9572a5bf307ca5d52d780924da20d3c7750a7a03140d352cb8d7e1adc2d352c1a346388a358c6870b661c7c30686b1116a1fdc40384f8a53316f402384a125314ade66382c6a517191c5ce52278ee218b49e6521f8d9a1bb2901d32b192d47ce7d08ee11ef9478e3bb866ea3a7035c7ef51cd8c5a22ca1dfc533077d46862989302a313170436149e780e6279a8b6c6030bfe169a8b5c777258142de06291e296c333540df4b1b858a0b424a7c6052c8123ee85b934b129e2d8458d8b390d7a2c1c5ab851714360cf447d51018462495c2ef8128963744045b08b1b216d44061068783030e253c2a1934c96372c6c10391009637146458d8881245e45b258dd16b2c7a0cd43e3834914362c6c5ab8151122d45b614b8b64a2d708343dc8b06a2af03b40185101852a26c285bd2b916c542460ec83b28d8337e413186c10b4d413e06880cb123140ee349923b1db140968d1846d27c13f7e103921e9e470a4ca294f1b8b36177c2ee807700613c0e381873a9dfb0864a1b4b9d8a622e72750c05327cd39362ef82210b821b848cc868f0c46169a2fcd3f10f2222549f545f78bf215e42fb4253806e094a704c5e12a29007600e95ce9bf30074a444db1803a55226a5c01d2aad34de00e95be9a5b0074ac446d1803a1b420c7c01d031d33c600e95c499ab00749a84ca9803a53fa60fc01d2a3d2a6600e952092e30074a7c4969803a54b24adc01d2a5d255e00e92f492ab0074a9e494d803a54e24a5c01d25d9252600e8d4a928f00747264945803a307a4a1c01d2775250600e93ac927b00747914931803a4db2497c01d25d5193600e864c8e8700743a147ff803a1ffa496c01d244d24ae00e91a0925300749014925803a47ca48ec01d22d5246600e916c8063007401845a7803a169a48bc4e12311054e0a9877b2601242e34d84fd0921242602189058d0e4ec2481c02d00360522480c77f26c90f060f383c091ff1dc498f48eb895244022c8c6470b210aa602582a891cb0e8454c456f840615ba471c2d72bd9237e10491cc91b713640ab48d9868e58b246bc69b2bc5216e2d88d368f731e24adb464b8412192a0c5c1592b8d02260c580888e8f1b246d846718caa3f7a195c1192b810c5600e827500524a2a13bd4bd2b0506b60fb8670834f08040d641918a7242da0c0c4b122ad05f60c0947c827b04f40c88277034d04f60c8813d0efe069c31c91e1044609cc05f8297053205f418a8519027a0a5c0be930312390c56014895511c61dec812413d862a069c09e80cf122e069c112802d0442006c367814b06660d1cb25413d834e0c54067822304e6189c3a3817d005224744978647027a0cdc19589128e8f0a5418a472b81ca1fd21acc5432b6505f60d3817d019e064411182730c4e0a6414a82250c9e00a44978919123a191c1b98913065622cc10088ea86570d640c8417d832200a41cb8223062a236446b80d706560814395855502fa18e413980bf268e23ac112822102a2054c48b885512511cae0c883150efe069c99b892a86570cac48e435b840a1ebc8b791ff105e22a43a3827a86570a5c18ac8d9125e235c3dc81a703221e0c10695ef005206440d3892b0f3609de95c892c834f23fc18a88d705320a5413b822504460644327832b1232247449781fb2c0a20c43ea81790f0249e428a8925034e04b4475432b852a064411282230c9e24641ba891c862b03cc1ad872b10b609c446c817903f2031465483150656245a395c0f312921caa46ac78126410d6e07982230322237c079835b0f7300a413a829a86b70d6c46c8379122509de11282230322193c13b893d11aa252c3dc890891ab235449e890304ee089411181910c9e2534485837911c9235646a893d052a216e111885a91ab235401486470c4e498429988fe8e5700a413a960284ef1cac49682771202236c7d1894491b7089411181910c9e250c4808179052a0a5c46d89470eee3c6a13bc225044606443278919044209dc80d4317a56e480413e427792b600a4496827904ee24c446a8553052e24bc3bb831691ab082410381fd120a0a5446a48e586b62502395c22300520cac66a895712121cac472829912e2191c3bc8969017e09cc31392de92d3089411181910c9e252ca57853912d11cae66a832b12ae242411282230322193c4a5895b0052088407980c528fe3bf413982790c7225c4395960499ab0cac49849638c8e4d52498c93112390c5601480d7072e08941108efd1e060c549a3495b927a0a5c49e8191005223fc496892f052a191c3bb88d72466200c8ff888511564abc750866d0a2a24ac31387030f691ee61bc87b8927b)) (q (ReplayFast.packedGroup 6 0x3822655c04525c1328e0229634993b0114b0b4505808a141223dc04508f5324e0229622991f011494a4c85808a4d82641c0452c0131f602295b498ef01148284c73808a52b2637c0451b5102b602280ac8d2f011434b468f808a1a3a04ac045012931ae02294f098c70114a9d4143808a050a62dc0451bc5315e0228e2098a7011491c4699808a1a62625c045231d310602293a0985b01149d44931808a24c25e5c04526d52d5e022934894e701149974a63808a47a2528c04524ad1d0e0228742925b01149114891808a24b2405c0452331045e02281168edf01143b741f3808a07ca3e1c1fb06ea563c93e476594aa134c5284757901615845ad84db16ad158627094d88abf25a4376455d80923b7a2adcb4315de2d2c59296491691099e02281af028507be02289e707f104a63c39564808b38bc094855b098238a40948267080207bc6b38d711b6e39246c4804519e904a60948e3b04ce10343ab8d2b04ce07bc2a24129825215848708dfe8ab7099c2ad855d1c2a33f46ca8e4308a232f22adc55b0abe15846168e5514c51d5e13383c518c612543e146f389c22f2a2aec55f0aba10ac539855f0aba156c62084e1185d099e6ef812927b61d5c13387650dd11aa60ce87aa89db165c2c7860684cf13b46ef41298d5232140948d2b03de32bc71a889118a61bcc637854508a2099a379ccaf1c6a350437948918d5232bc71a8d9518ee312c4488c6e98971aa464281291a5607bc6578e35078a1514221826798c6380c64741298d5204a419a87570eca321413386f094bf16ec518d40323591d7e34292988d5338bc094816d066a32bc71a855b0eca157435485d70a8d1bce09483350de504a60948e2e88fb1f8c137c7931a3d04a60948c7c84cf0ffc979931f18e504a66d2812914bd07a613f8272825328c40f7875f0eae07a43b2826f068e04a43518c570dd215f43408dc90d0e1a142ff8c5b18d605a4117847d1b16355c1128c4b1bd645b40108267058d11f62af855d1b6e124423e8d4698d7157c2ae8d7498b735c417a8d8a825309bc0948c5b19e904a60948c6782d22862094c26f0252350c6b382fb1a62126467a412984de04a462dc2fb1c9104a651887570eca33d40b48c5b02521ba262dc6e51c91315e62b8d2b03de00e47c7426f84de1b9462d4c639906318c6fa8d07092a35c472f4c63990612b424b8e0519d1316e7248c5703de156c2af8bc3177e136c3544c57892e12c467a8d711c5109be51881ef0eae1d9471d86e904de359c62d8d31193a05a424c8c5698b700e4a214c5783de28ba52fca3118ae156c2af8a5f14bb134c2708a5c97f72fec26d8a4a98af156c2af8c1b1832136c52d4a3187fe104c2048e3b25e637fa117c0391ce504a60f78e3b025208bca6146f38eae1d9437646a983de156c2af8a2f0c5328d42dcc4d314610aa601c82a9275d13b6657862885531bcc3b6422f8f3e1db20f7c1ef18ce0b246578e3509da1aa42dc8d2b1b7e0bac67a822f0552046404d81bb194523ee3c9949a8d5313b40f78c67059232bc71a86a918d6316c63182eb18ae04649fb8c530dca08ba354c5b90d52319c1648caf1c6a34d46b4822f19ea36349e98cc48d5316e471d84ed18ce0b246578e3511f6343c64e8695024e08d435485ab1a7d23ee2dc8e3b082609bc3dfc5b124051aa671d84130f7e09bc67a86a904a516e627686e503dd13b663382c909da16e46a18d971ba20bac68381191cd623ec9ba8c931936509c6fa4c9b892a31362078fc491f70bac6338d971a0e04641648caf1c6a08bc9fb8cd28b7316e46df476d8072017404345b998ce0b246578e3505da0bbc6878cd7023216e411793f7193516e627682ed0eda347425082ef19ae319c68781ef1a6a16e441b879119563424626801511f516e62dc8c671a1e0b246578e350ac2396c62d804b21c245fc69081bb0802326c02083c899570bb41778d3509da1db466b88fb002a012c9a78d211d2a37c247dc2ed05de335c6338d0f023235fa3b6c2ed05de335c6338d0f02320b249cb44ed89da34c472f82ed1b8513b62398d671ae213b20f7c8fb03de36cc6cd82ed1a2907be47d8c671af207bc3b2876d025208c4198908d19c51db667185c111f6319c6bc8695044a0b243b6875f03de1d5c0f48765211a3994198836f0d864404131801c98cf23ec1648c6705ae0b541698d431a2a1b9464eccaf1c6a33d41178e011935319e14e8d33053a319c6678d1898cf0b246338ce5195e38d41178e011955319e47d86e51b35099e133836e91f723ec9a8936d11f70cd447d812719c523ee9b28129066a1d940f78c670662177c9bb85c1065e1a542d3875f03d223ec66b936f1cc923ee2af8561066a1d940f78c6706624a3c197869505920b7c9d68d670592157c6718dc71b72370c26088fb0135319e9b281291ace157c2b08e8f19b24a3c91e8c6719f633e46758c57098205b450d4c67a6ca04a47478cd9247a0cd46b3855f05ca34d46988c9d18ce130450d4cd999b20b946845365866a4d9467153ad8eae1d948c486f0a6cb0cd43b281ef04620cc4747936526db0b9c16f8dd0a6cb3a3c9a8cd4305c63462747c335211a3a3c68782cb1a314a46948824899c74d449b28ce305be33929b2c2e505d6366a9a8cd1519ae0b8468c534f8abe15849a6c5dd07f94cde50a833d1665) (q (ReplayFast.packedGroup 6 0x3f467e893b49f770bb416b8fbaab6b56d459e4a5d89be2972adacb0b067a2872ad3c32f26ee2472881d1251e66111487b4e8f893e3a3c8815337a66e2c02ac7d2530a25255e9bb8956a11710248455589a156423c22690a6ab031a5c2664a3b97120cdc19e8a3a857b04f415e836ea9df04840f942b385660daa727ce4f143151d609e89429df72a245a783831665353e3c286ea96632cc4a774ac99df6288255ecabd15922ea41bc8be69593353c1bf8b98957b2b246a78abc966351d41c18375166153be54a94ef150d55fe29c853d187955ce1588368aac30ae41b543a983f61dd41d45559987a2fb41bb8c088e4f1dd43938896a4f71da489f526d8e823c0c2a442bd84c60af41b64ec9923213325f5c37517d53a0e4b8957c9cfb3b2473e84431d053b2622884451d912c4e05b8268890b00b424248db96722cd458988db15d939ce9368e7324f633a2aabca9d173e0e0c5da477391ca51d2392cc2d08f515b63b987250ad95546a6f8e80aa9f14c42958c0caa933b3c87b8411228d30ae298852b185554f6366960caa7719343b75539a5aa48c4ad0552f9d9e059c7c94e5f9cbe1dbaa3cd479057d54b62fb9521a6521e5aa8fc969231e1cb43b75515817210e2a88cd0923dd53fe3498304a9f31c7c76a5123830e448aa78c1fb04f55366381876e9b73082c07f808d011e36e2a66c13f028200c2891c1e70782061489154bda93a15aaa57d0d51e2a114485c49e7873a279aa56c68f02fd52ae0f18d8b191e0c12a53c04b2ab1522689091ac94a302a4528402587720092a3fc7850cee1b7c6a052c1a5822152a3ecd2d18a50ae615982b90699519e2058e98a193084c0834f17a1b23c5c22490c8a8af078c05e891ca86f02e46e4543199aa323a9fbc30527e3123446453c98dba4ea21b2c36502420b1a9ddc36f0312359c1b5410f821e03ea9dac39d123a00c40f9812106654ec671081f2a75b063cac04e17804e22f2602ca15169e2c545808b4b168a05447064a71980a302450c8c0d1c2e301a0dfcc95037d29ae5358a6d0a3629c29d4cc9d25954e8650e8b3d06762c72880cc9523fa486c8805397822e05126e4ca631b914db69b6936f8a6614ac546536d96d2149c548536b803e0ff2718c44f1c611b56026956087d71b541f553699b3a2c0a915d22b1de130ce61990a6a6cb04f400e873aa6c31dfc33f875d1b9d4d463ac934f8ed619fa571c51715c52de63a98b78862f037418b5349822e4ce299acfe51ff2102474c532f85f64fda98fd0210886409a98ac39d0b4e390c34c938ea5e73ffc778844b1fd54bb6599896b16954b8605b8030968f2d2c50a84db168d4b5e2a48f030aa128266618a089ba31a3c34c830485d3374417482e71f314a660f587f4a52b553c5ed4d75943a35d450d52579c860cca91ec70d0e1245b291ccb2d0df22dc27d4ce491f5144ce2209132a4471d8c3aa86eca40b36c407d8c2ca40717747d351e9a2863b4c20790faa3333ab4207908e9aab28545a58a891aaa2d128c7c9690dd1448e64e871086e306240f9811d06e1388600f8e20a20301141fe506f8d2e4942828c04507f5410e6848242837f082c0df4f9f8b62466a7c0ce430edd3de6367834712cd3d263be8c62934b25e419d89a49df70cec5904edf94a20922747c4b519d139ce67484b924d939ae30b87090b4d397e99a86d50b4d1d963b28c119432301426d8c0887d70fac2f547658eca138426b8c10982b145c2968c149cab080c4c04e4d897212dc8824e49895e12c4255910e9c871b5c36985a69c7731f400e4e358c421dba717d1810ddd05c60b8856e9c531b74371876e9c43009c0b14bfd8d3245925fdcbfb17f9385609e89251be937366ed8c6908223732704c9690dd538168c991ea9c0737d43ad89669c031c146fa4dff817222f2192c5e7064937d635e8df18efa1cea0e0c1e503ba07026f5c75b0ea21baa6f1c1b9036607ca6efc45b232537461748f529b93058c0f942bd857a169a6b4cd6921ad371e4b488909b874efc4a24dbf993e1bbc2e289689b7333540f94db7823200c26d9c10301fa07ca423c065108d36a62e49614930f261c6d4897d026225da6d4c12d025e264a4c3c987138e04ac4cc4da59b4a3bec2d58ef89b4b16c42db8f489b37378416081590ad5143e0c7850e9b2f25a46cac0e31121363605e80309b1704740b142e985ca0ba48004d898e461c848a84d7faaa2139a6bcc7670eb21bb26bac4d909b628524d8c9b5135613644d84d7186c209ca6b4c2f11ed5359e34c82c28a13086410d8fac887f142421f4d578cee4f5a21fc621087d351e89b906f2086433c07a91229a87429c841872321551446696851086cf0d9c1344d41873650c43b74d3f9f223fe416c906e9a6b06340c480309a671104259912a9a6316fca034d2ba11e05ac7bb47a78f4e4c52690c943020d347666394869a331b4498d4d1585564bb22fec3eb0bf9343e18a828c9a1301c403681f29a0f079490290530caa11ba67ec86304e533ee918848c99f3009c0a44cf5828606bc0f94ceb8096050a674cce919d63e7c2598f7899d7126c24e8f8099d352ac7d44ce58e0a1cf2671c20d2539336617894cc99af1ffc6b24cd38d9a1bc24f3c6d902c246c4b048031128606340f94045808a279a667c04526d1331602292d6997b01147264caf808a) (ReplayFast.packedGroup 6 0x4bdc2fe88e38c6a571a2fec24f066a0ffc20c808f28e60d1c13690690592041407f8101053203cc09e86d500d601e44718127022e0bd4018836b013a50040ca8db919aa56ccaf6814f2956131c28a94070b5229dc2fe8f3b0f563fe4256900094ef0b2453b8fc70a8a1eac7894a779432556453b8c3f18160ddc5f74a7784064e9c91745fd8bfa1eac78e45fd8bfa3f82471d069053204f418294ef0062532477382c68bfb3f6424b8fd6849f106436a806b00f2557c731809124e20124136824f0bfa0a6c1a6813d14ee58144714a778dc629da471c6cf06120cd497b906919ce31c477b80a104ea0ffc47183e508da501c0a9858f2a71238e45e922b08b253ac81c85b12d061f8440388e30a8a40fe25684af1f31238e87e905d11c640f277bc31d051a0794908836f290117f612787850cea18e4a56894e849f09b40358091009200cc9388e632abe04f420c86d5068e1e74127829b0bfa3bb635e890b98e23bb22fec30525ee41a414681e503d64e44a0482c72b1a165c908424f868e0b24136813d0c4e0cd43c286750c7218cc31b85fd1ba225a48c785a719561a8c6ad8d0b0b9a0f9cae0824f1dee15dcaf381d906d240fc48591c6a07f2cc485c4ef78eae51a48e3905f21fe43ac07a903e849f0ffc1278ef70aee579c0ec836916613bde915875728863bda127c6f528d24834aa395e70a9e13bc12790b8a247448c0de520d8eca192c3938c35987a483461a45fd8f0a17f49e49566ad0f1ddc3b88c3cad0b169c1f38e04a0733da42a29039217d5a0e77191acad0300c4b3fc0bb23d559f6399872d1f0159ee443846ca5c30c7ca7792e103e5538ea2991eaa08b113ca714c2f9ff63e4c892904510f6452a28dcc350a3630baacdc1e32b3559e623595830caa33bab3bc58f256d59d68b68263058d59ce0c78512ace30cd42b58e4ea76b1b3c9da4153977e2f0c5d18153145d59beb0382689dd71d9c3ac86e8981f4e7c1634c0397ca303c7758c02a77f0b149df8c6ea9df0474a774e8f898e1072739c049035e06d46674ce99ce633a425b8e8eacdb1cb4528892aabcb1e1caf2566b869a1e1cb34c6cf0dd10d761ae8a1caccf283c19b8a1286bb27bc5068a1106ba288253bc39f0b8a3fcc581962e94df29dc537532b8b624cac11544379c6a10dab32caff2cc725ac5854ea59ca616747524c199832296c60d815317f1598671a843c920f1d941c88a6f13d230a43bc89068c43171431e892b0bc63be230ec61d0c4224b2b2fcfd52bae3bc2b2ec77d0dd5596e969858b0b2e294439786c2acaf16fca0a94f32b05595649586eea9b31e0ca6c4e358c3a38d2b28c4832b1920d6a1d8834ac9f13ec245564ba256111479c48fb91f61f8a224cf1d089243a2b24c20b2539590616b82ed1f6d58d65838b0b141a054c57f407fa93616c403f54eba9d643e2b17cacd2b5958b67a4834c9dbf318c76f4b038e8e24f477c459995022c0c58685991615588e09e8890ac2f1aec44849e793ce089442a46f389ae1bcab0acf8f21f958263828268ac0f188c30f8e28ac0b4bdc3c386ef20d2318c1a64ff3873a1b3c64e4c718b1631c27e1d25f242e3f0c9dc4839a26e45147fc8ff310723e42b00c63b1c113b8e0238ee2abff49746b2530d8e924c32afcc77d1c113e061ce8f80abdb05f466a8d8cabc74344799819d1f25573e9cd8e04ab931d1c6fc4835906a1dbaae3c63b1df157163be918eab8350ec21d84390e1638a2adfc43b0872167495b55b781c6523aad0d0211dfe1114813557f81c6324aa9cd2511191547ea1d85ef0edd4f1e2a181c495932b245a0436186c2340416349418d9e25029d7d55f263549762ca858d0c0d310e965922294ef310c53b8a789887135c6214ee3807e010c7715107830a2c4a877d28d1be941a63ad87510dd1401e44395a528a53fce7c88f31033a433a7f8c4cf0992056c753449b8936455258bca17162e0cec59a4fed86ee2cb27edca1106ee28827e9c20b038a06f40f38c9322453ed65948b3706ee2d7a7c6cb3716be0e0c5464be187062f827c3c48d05f93be63be951e9de7088c092940904c200c256dcab715b60ddc5624ad395ae2b4c26d89fe9ddf077c0de4eed8dc64f22774c94908dd3b9e2ce95fe9cc7006492e490b895e125477384451f0d093e2a28eed1216093c77784451df1093e2d78e630792111441b8ee91de6206c1274ef7a00e15148834eefa1de3fcc77785449cc73f4c7f68fb50b5e398c1e44eef9fe641a416c8f8c9ddb3bbc77b8fdb08923bb277bc441088a3bda777ceef1fa6113c7f84d418f0a3502354c2eb0d511ac616b86b0922f080c48b4cf1827a33c29bec5332afd393620c95389b8712c472646738ce6370a66bc61719ad4bae34a92b69533307c54c43ad89720eb2159c7090565356e34a8d5a99cb1e0c67252ad86924baa8d8c047275d0d9634e83648e0f1064ad040898e0e0222897c4fb0b1a10f4013858f091d29461188a509b2707dc9be445f870a117a473c64511cd1ea63d48e228f7b010c3de4c6b8a66364a36cc6d92361185630a8c6a928f04f44a34941a6ee2502882d3a52afe2b5a7d4d20922853deeb0390aa857b062415e4f3d894e3ea2724cf7b1c923cf27bdd105221612dc7bd4fa9895a3ea2699d0f5255a3fd42a28d33225d0ba617493c6a15b423c7b284b92159)))) (q (q (ReplayFast.packedGroup 6 0x264080917d00f230649fb94a70362061c127d5170bf9001e003824f0dca10742e4959c82a7415416c8f6a800f001c4a783b9000e0a6c37e96050836579c127939b02a6557ca4a861c8dfb093c1dc8007069a388c19a80791aee1d5c7fc8f292c69187630e91ea82a7001c4a7824f000e0d3471183b91cc6557c09e83ff053609c49cd86fd0836180c2ff86150b4e054c6bb88bd2a3a1a0430a8d650a7e122c464922b106a35a455fc2ed2925241e6b48fc682a70ee4127829b2736557c45e86fd0c2a04f437381531aca307c39e415380f20ee4003834d049e388c14d86fd08361b9c30a8d7702a6180c09e85ff0b4e17b49cd826d04e2189c3678e63066a14546b28c1f1926558431f890727e223247b483330916076caf78501a87a1402483c90708b1054e367813d066a0c7414380a10866054a37ec3b904da0a6c127841d1cc61bf24f3c0490b06343a003c0070772398caaf813d049e0d1c36695932c4e4c6c045829b009601340248e8f0c0617fc3738abf04e6279c1824abf8c2a4ffa457d41d15b519ce33f91cf287517f68818449a08a1122003c2c90772398caaf813d049e0ffc1a393f5000e1e1caf388af053619cc9cd85fd0836180c2ff8c1f24be187470a8d3727ee09c4340894ba45620d62a28834915f04f4302896d16fe1b24365894a906b3c7487e8d7b1fa919ce12783b9068e398c9fa8007053617f43c386df0bfe4e6caaf8603106a0e9c0ec951d2bce04f492f854f1a5a144c9c89409060917f61d381dd03b21e1c73192f720d24e446418fc3060916a6a7594cf2b41001e0038605157e093c1828ccf1be62dfa003cabf07720a6c003877d060a49c492f813d0c921d0439e826d0c7609044924007849e0ee414d939b1cc6557c30e800727b60134048831525ee17f4034828d04d61d5caea4007849e0ee4aaf829b2736187455f8d33068e0b2409e83ff060a49cc92f895b1ce622bc14d827504da0a34339948f1aca16a491594eb2b42001ca67461d8876163430e959c9a6715443248304957f0d1c1dc8e63157e43bc31c8347157e1df41dc8e63251a1cf487782f52abe04f4127829b04da18d431d939b2b7e25a4649893d0d0209c416483ff29d248ac77193f10a8a585255fcabf0c0a093c2fe8b7e999f181420e4abf87720a6c1a38e63157e4f6c02692f701220c5442080690b1e0a3412d82c6957f123412783b9157e0a6c9cd82f50592557c1ff833500f233a420e86030bfe1b9c36f883517de34cc7fa8545120e43a422390fa97df32746b24adda73e3ed255fc29b27360d1c731955f0fa2151c2468e19058e167434e843b0a2529de1a390ee93cf59d414186988dfb0134048831525ee01a41464649809606dc0d88cce8b972fb437e8c368323064456b450995ba135c50243b987720d34047813d020a03fc04689e70d9e4b842e581f302b2040453b85088b97078c199827f237e4b4a284c08d13ce03fc082808f027a0ee41a692e119d60284a39833500f207cc0b0963487730a441dc44338dd21a5c8b643b9849e023408280ff13ce023c09e8433006202dc0f983472956564c25f8101157e33c417a8195017611ac04e82c90b960a6407983ff279e09945f7959d0b52142497987ab1e4e3cdc79a8f051dfe3c9479c83b90c1624348e086870c9136e67f5844b1ffd2fbe2ff86e722da197c34b4abf820a03fc4f3808f011a093c09e8433006202dc0f983472956564c77994c093cf04042e582728ce7165492d86568ccf43f416d905c8b9709b4047808d027a041407f81010b9633c408b80311be6335412780bd083a186414c85bf1aca0d640a48cf72b6e560a2fec41d0b8e56722e5c08f07aa0a44a39813d011e023408280ff02020a6412785fd0c0617fc30a86e70dbe4b542d386670b960d346b293b5183e588c39e94e10ce5199eac98e2328d61a7c182834c8bfb093c20e45cb827a0d1c21985cb006205142359477060a197c64145cb827a0d1c21994370061140655f8667157912467028272849f01ac2e5809100921244371824f08321b542fe827304be096c1418e290d1e140439788c28a031c448f58501118517f6371829b04e6473c70245cb8522468c2e580ff020a0d340478101049e1b5403585fc8b97040424886b7049e106436a85cb027a09ccb0396848923093c20c806b16fe41a4248834d0d9e279c048829b00922fbc9748db902c2467c8de8eed066536e6127841913ce1244b028db89ddb55ec1394db980d6024402486d50eae3ea25f7c419092258144f3806b0122012412792f720d20d347a486d51577154446141539192054a53bc14919e1279e14891a3020a12441a6806b011e03fc080824f0daa17f609e82732cfe4ed2248c24f00d60d1c248927108322dfc0358091009200cc14d8e6305921b54139830504b6502416388c90d0257747c7965e8923041407f81010daa093c047806b027a09ccb408433822e53bc182424f8832093c2fe834d08661b8c7f985c5027a10d414c86e31fe656b221ad5c90bc23be2219c4190bfa0d343678ce70dd24bdc1279473011e041407f8101053204f431386d500d60cd414891a313ce4ed40138fbd18e22aec395843508664eb4a0381f30b1e0c7c24881492aa2239605088c90a6b2e8c5c98bc717862a8447286f90a6a0ea22fec24f053204f4776813d0832) (ReplayFast.packedGroup 6 0x59c25cdc60505260a5c30083cd07ea429471585fb0cee19f409e9281266e1b3c63193150bae34b471a854717353dee30083cd2b964a047278697878e43d21fac293052e181430083cd0bf619dc33e813d0d2e468c7ec8f7b073a1b3c98a83f5066238d494c4fd98c0a18041e6919918653dee9408e4f09be4e8234bd32d168e022c0f685118bf6180433b867d027a144434b4d018db60c1a288c08b03da16742fd867d027a1b3404592c91a0238d40f185109a031b34ac992c909fa314a646cd0119191a5e2d386d10d2e1322661d121045529667bd908e9413330c5048a5906ea2922770c0211dc13f5e225909e9fa73ab40b48f649fa326ac5998b432cb22d32388c6230e210fd69f083f496332c6459b833716093f0e80895689e7b088c73992cb18353cee1f680769e5317748284f138ede3bde62b865e9de717749964c2398ae169a2f2ce4306610fd691883f5184617941984eeb8cba3baa776c6cd07f53bae077828c9dc74c8c2d34d75968e35d427284dd89ba2d8a770c01f03263422755c0152ac50ece0ed83b291eb4e3c8c5461b8c361e248f28ff311ea320a747d16d1ce7187c311880a9c6333eca044e0fa346107a6fdc0532a351ace08180fd2691135626a8a6c8d5b1acc2be86ac9ad354a48fa8d449a670bb48414d01ac32599a675c9490e55338e96880212bc132c63ce92130115306e37086db1961179e60d8b008997467c3ce84c90996179c9094ccf881e10047554cb191221a3c8c44245ab96090c8d1824502be3e9a64cc5dd0c0d30ce50a8b4b09c22d1260dca1506722c5260cc12106dd305ea7782c497f7331c8ed4be78586071c8884bb59866423a571c39919c606f49df81e51a0e11aa56dca770aa111a64a48468959f320c163858f291d29de94b81c48fdb434c7b590d70fda41524b6cad718120dd45f648e5a4c614b457146bf97320ddc5e9444991ca2ffc1c28ac2887f10fc60d4007800e0e741a681ed0eb2112435f82fb0d7a38ac4b68101276e29dc36a8abb81161d5a53bc1e7218a376c07d85511c6125b61cf829b2832077c2bb81e701f602fc0de85511c62376a224c00712da0404224827328aa3bac404d3db23d51126003896d0eb21d9c136844927b61ba2224c1010532001c1ce834d059207b43b583351bb620242df94f31c56022cac18a771c561d649db8101157645f45fd8b4b117a11241c84abb8eb2376c14c813d0ec202340478abb117a33dca0380270e7a150cb278145119215146934abb9bb607c40ef81e7017a48ac70880310a8a481479d48099bb62aec1ff917d078e32e47088e310c32394c6938e451012389255dcddb01522aec0208d27299e38da55dc0a9157632624b6c767073e02644b6829a9577011ca678cc894ef10046fd48ef8d7a41a46fa48bb9dc223bc25588ba91df3b8447791f2929f03144fe4835906a29aa457cf3d1c9120d626d851a8c3b538c13943d3915e2b6c6588c0c86cb2d3c59983771649001e0038099020a03fc0808bab22fa008c1b283d30dba187441a804b05f6386c7e8834c91cb0e041bf8ace906b0f4c00393ef000e2eac04c810101fe04141b283d30c3a51cc37186dd052245f441a834d11ca59bc13948e581320a4408096492b4a230cb2d833303c63b642a54835800e2eac04c810101fe04141b283d30c3a51cc148917d0d7a09ccb3796492b4a152c461461d85ee356c6f0831f1ae207ca1e9c365000e0264148810501fe04045d5917d004618741a686cf07a6012c6758e1b123a31047e882c51a0209ca1e9c365000e0264148810122fa0f4c3be82730e76188cb0443d3800e0264a3983650c3a0d3436783d302022aec003809928e60404aa843d38132041407f8101175645f4011804d07a600c47078fd10b1e298c6b882c48c432d3c1c18a888c3b0d1c1b2800717561884a53861d000e0d941a38621013251cc080936715751bf660d839117f1188604c8291020a04045d5917d004609cc310893103624d9c4614621837a0d84182461d94ee0c1221fce6d17f10d96003843f06ca008c04c82990dba1b8c64e86e50b8a10d4ad6443f86ca1b743718c9d000e02642e286e501fe040414c917d00460f4c310892b20e2165c9418ee9287617f21b2c00701320a641b2961d0dfa01ac04b804b04da0a440808bab22fa10fc30e834c8dfb18eca798ce68c3b0a6463895ff2146507c97b872b0db2331caed443fa8e658741a38305087e18743be928d0e79187614c8c712bfe428c97b872b2bb659dca03443faafe537a1bdcbe706f6305a1b2c00729ce0d921dcd3cb26622ed21b2c00717560d941a39375000e0d9471183470d9e09b41dc8cc7087e1df431d8ce70e06355c3b7443f813251cc313810105322eac19a8079087e1e9c27694150dce49441628fd311c910fe60c93f11ed202849e58bb48773001c1b28e230d9e026408280ff020245f463988c9077218ec67395db1aae324c2fe43b9813251cc14c833500f23064aff87a686cb09b4003809905322eac8be8023069a0ee427694150dbe24b41b295932636012c18292b7290d0d9604c82992cae041407f8bab22fa37241b2843f060a026408094a7036217f21dcc00701320d34136917d004651cc83492f72b060ee436695932636022c02581e3060a0dbca0443b98f4e0d340038099020a03fc5d583351b92)) (q (ReplayFast.packedGroup 6 0x25a48e384cd182120be31a863b11d60a7c09e8627066a302461d8a6d12661df44b4882f0dd222342f6866a92db2aec47582c917da0a7c1388a391f1a0bd409e83350c7618d4569896d15ae58ac1a389690dfe2d24608c3910ec92b5e79f8e6d1f4206745624ad38e0a58aa51cd43d04da0cd41828ad7024e0f4c51c8cc70d360dac1b4875b03c613345388e6d186a0e0c5694beda1b23ad47e690bd081e151256bc6350c761c4c19a826d287a0c140938a39059204f4138910f237e58ac8348969124a17742648391182128e66048c3b15ae52a43bc88310f861f545f68cc70c9e30dc61e838308fd23ae13687270d36339414f833511d646642b08fb90d7e47a42708a27944e28e41bb8a288d7f1afc5d4519991d609c48cc81c504da1c9c34d8ce5053e0cd417a91cf23d2138428851e9a09639b483c83511645473e475826d0e4e1a6c672829f1fdb2dc47f68b3ca38f49fc98051bf9e7e412c802915b1cda41e430883510fce20941c4519984da1c9c34d8ce5053e2cc4475c727053e04f4136863b11d60d342b0962b124a1c0cb1487fb2581443e182811b0efa58ac38193008d37331ca43869a99cb436486f84ad217923ae13688eb060a0d1c67248eb8c6a18ec09e89692c56339c37f89250e06307c2ee9265259258c45a388eb078e443a570c52b0a722a9a34dc36b06d21a6c91d480d8a3e14e45704727a272452c25090f685e70cd450e8b7116de2cf41008933105a2034179802f165a48e41bb87270d4e0d1c58542f3824e0cd414e82f516161a9c1c082f2a0b32c7450e8b6f167a05445604ae5a8e2331c931852195ca14845704f47981225b461d9503185133a6382870315aa2af214fc34b053d339617a8d1d19d12f3e295851f179d158682c9486853f0a3c1d8829507322aec09e829f160a158431d86350e7a463c60f89250bba25669968b008ac3189c2b086df17dd158637486cd141a15848c14835a74a4df4553429f86920ebc1368271053e3d1c050809b0386061c7dc852b0a3e2da214fc34907620e6455d813d04da09c419a829f0dbe16fc5f7873d19ca307c37f89250e060b042ee82d7265a4b245a3429f87321ba483492f70d921b34b1593bb05820b5c0508fb9053e256404d429f986a20d414f5059998e46f27dccfb920b1460e5868b0b13462b9c323963e9e8f3474674809b1e8e4e1a8b1c3972b7144864d180c515012aee003921d157541fe9238006a0f70d2c0035057961a2c2c4d18ae7077e2a02807c6151ac9402e0208ef09f775904a374fb99f76403c169907e85af415c80582d71f71402e83d82d32015415e86e905705b63f2a72fc75b0ec61d9c72f5103a7361e747754abb800e0d2455d50ff9dd61e748b14abb800e2aec923506f893a43fa68ecd1d28112f7ea4394ff091d2afeaed85490bf9241e55f890695772aec00382951cc60d2c6bb83b10732440c37492f70d9a359c8378bdf11922c12881c41d027a2b8a5efc7571a7d2b8e2e286dd2c5e327421a429f97be30c45f6829f186d2aee003828f052a557c731834b1aee0ec41d78399027a09b413884190dbe1b942df85ff0c2a45b45f78c1f2c56371c32f8ae30d42394c22c846b03d62aea571cae327820afa55fcabf20020bbc7a94f7b95fa2a041ba8afe8a2734b42894c5380ba17546294a7394e63dec77150ef924a1cea3ddc7bb06d2079478d4ee394e63b8a85ac11918dd427e34a814aa12719c49b54529958a301c2948c0ca0a3333c757ceaf20a2424a776c02101e253ba5eccb1d16160ce450e4b898d963bb251dcb891476292c19c8bd89457175464b93291455426e59e838116e1425e3c2813d0d6a1aec326867ea12b26e44d48377134d1c461b187109a831e1409e8d4118dd26964d289a8a1170204509505fa172431c22190d4a0ab06ec9715051880a426a224c4492aad41164d4898f070626e281cc5310ad93c462a885fc9e1f07aca2b46978d2e3c3c227845121693c3e788844d1e1d3f869228cc72a293f6e59b8e6d16b53f660fc898a9e0f081c0fe897687eb0fd409e8d018cf218cc6df4ca38526468a629d24d0be52e6e6f4915e96930b1ca04954c87eb0fd47e146d1942a135c5a24697a12e42542298f068a233f6c50943f58c0a18042fd85112306005436883f48b47052c64643f58a220fd430286012306014c34b878b052e465c0ed856b191a566418345118a2208c405485fb0c0218141fa878b027a0a4c14b86772346462c90b932d0d9e318c98a8ca30e16188c13980bf0b45144634b85fb0c0a0fd43c58299052e19dc8cb8571242e076c0ee81df0ad64a0499691e91c9e14441fd95b1002a007c01087f51736051483785ef101653b2288c78b232e077c2fd8601027a1b34a3e85108da30a4c8f746978d2e1814a07469787ea1e2c8cb81df03b215c433b82970c0a0a647ec86971c96296413580b1210617bc629880b2afa0dbc68083b88a231e2c8cb81df03ba076c33b86010c0a04f436693090a221b4471a87f52a31168e5a48a891666168c5a746d1a406169c36895809fb346648524f7b84c6169a754cb0b161e2a041af8afc84a30bfc1288306999f333c8458ea88e8704fc3a146978d2e392c0dd958897374824a15929501a51a5e52c94a11c950fd63028297052618042fd83cd07ea42947bd8b9b265a468c1fd80730d2e) (q (ReplayFast.packedGroup 6 0xee44a5831d064602847b4893285670d24159947305350ace15d8abb07ee0acc56cc5bf08933bcc30342b387ee2aec15d80e304da0acc21fcd7528a10fde15d839d005e0fdc2df8d570d9e324caff43f785760e740718abb04da09c414d82b3087e3254a4e93ab18b60fdc3679069168e339c9cf83b921b63f2c7598b81218510fe13680e305660aec0178515066a2d1c04d86cf087e3da4673844886470e7414283231241252e7758fd0924306dc0d881f290ab1cc46498caf0cbd0aee1ce80e3005e145455d813d04da09c419a83ff05760a3c213841f0b7e18542ee8e430b4e1b9c340843324222154775828d269a18fc9c28015004205740a4833327e2248490b900f120e2b62490c907126521562df8cd715c910ce1ce813d233e1afc143843285770e740718abb027a09b413883490d9e0a6c1598427083e3254a4e86150bfe1b9c8b691a322020ccc15c86990576077410593bf01360fa423080551b191afe42a85a98ac2467a159c6d90d36467a0a2c01719f1038e1a582b3005e04f4071829b028a3044aff4145805e05141648abb04da1afc834892115ba16a2490d4b912411afe15980e3053604f4608802e81c700bc55d813d04e21afc8fe8c0d0e62038c496863b0c6a1cdc8c742b395762fac14d839f0566403c21342b397d60a6c1cf82b307fe0514164802f157604f413887310e6e150c2138c571bf224b4340865d12952fae1598abb027a09c435f42b387fe0514164802f157604f41368271066a109c20f85dd068e1b7c373879d18121cc46fc8bf70d020acc14d839f1dd624b431f8ad98a2a189c56c853f129733dc4a54ad9a87a3d1c93083911815276656c8ac5040a22ca4ebc9dd13320dd44eb45a98a9e331c1e94145805e04f41368347028a2fc42d4813f0282276414d839f18222facaff8c7125ee3a5c68749d9805e09b41a38bf10b5206dc09e8141027e2aec1388d208b5309b41a38bf1028a0b240178abb027a09c44ec829b073e3044aff855120d24bdc3c3876f0d9a16a2608c39f0c7618d4398877d160625a463e860693b309b41a38bf1028a00bc09e89d9181b51cc2a849d98c7618d4398877d01c6463c49684ed0c0e07b46ed8e2b0bba3e9c24a84ad24a6397235fc20b1952041a2d4cc711d56500412483fb0d7e371445e922b13b216a25ffc0bd123105161a3802f157604f41368271028a2fc45ff84270dbe1b9c6068ad71aca2fbc32b8d0c981b109c604cbef0aa20e7c9db829a97ff08c488680a900e22fac7554bed98e2501c2894145868e00bc55d813d04da09c4389863b0c6a1cc44b48bed29762fc48b682f50d42046c20f8bf705360e7c77581450a862fac2638d02828b04f48b68681059250040a288bd006648ac52f964b21f92fde8fe957e97e30c1468e88c897d706dc5f54bed846202a4abf8c93050e0a6a5f5c1b115ae07ca5e2d12708223b1a572c79d048e3e0256bcca912b60a6a56ace4509423892569c5d518d92afe09e863b124a1cf234ec69d273d29c685c8fc51f8d23f65e38ba317260ddc47e4a6d95b22b144cc965915a129ae48e833294732a842938bc093d71c0cb1449219f8e151485c402faa3a00ba47ecba3178a540c5db482f83b215d23ffcb5f151a0e1458246bfa9b63bac14d45658a7214dc54a42f385e61c9a28dcbeb17fd0a7e0f58ee8832343fc14d402f84da09c414f882f032200bc2b285610ffe071409381190d7e2d6c47e8335069a29ac8cf851a91fb46946fb46bf84e20714195811904da1afa3ffc02f105e29b488247cb8a322f022b2c7cb04e2416c0178191105e0a7c1a686cf06661ffc5ad880d05ae0d343678627066a14c42b28c3491d7542c606837317e120362988bc68fff58ac3ff8ce68f9700bc0c8882f0936026c050449b978614cc55042f3a56a0bcc259906e85e74ad424d910a805f20bc0c8829f04da0cd41a6839d005e158446492b50136046435f82f30a2e14b43e58cc7030a305462395b311be27aa3e5cee71c0d0bce1a6826d0c4e0bca3b4c28d05351afe3be962b26821d74637402f947209b43b487cb005e14ac1bdc6bf06f60e041b98bf68f97026c0508ae08ed31b3c138962b19ce33a43ff8920832320bc138880d0ed20bd40e2910505ea0714b15870315aa06423b4c80d105e23ac88287690eae09c482d882f053e189c19a86cd16b615962b2954f0a6230fc53088b323861914615451b94e2146c8e487cb11f923ae182829f157604f413682710c7618d44758a6c8ed309c43b44a6d905e58ac381936c901b20bc40682f51c9225b625984a72a1d2036182880d068e049c136829f105e25b40178a390a5629b425384a9208241841a88b2c94db0cd482c496d947214ac572480d905e25b44064a399472129c25490be9473437425990ba92db18d431d8305053e2aec09e826d04e223ae82d8fb1027e05043be962b12d21ba43ae892519ae0a3478d829b030656ca406d62b0e062b54406482f91d60a7c1368335105e0d341ce86cf12663ee42b0831f099a25b451c8fdb0eca0e0461a4a398eae43624b6c2710efa58ac3ae87050e0631bc85a8027038a2afa499cba307222f0a417c8eb053e2aec1368271059225b40e282f5005e20bc7da8bec905f25b41368271038a0bd4017813f20b62aec47582c917da0a7c09e83350c7618d441791e90efa) (ReplayFast.packedGroup 6 0xcba56fd67b1dd5295e0b5816d1d1127661018f0693af0b0c16081212489224e3c0853f2b091f2e5e787cb178521ee78780bd263200c2250c4a129951fb63f6962505c60b9c7e34839883a109c0359270903f14cc66e47edac4a34cc7e0473d9cd60dba398cfbf1ec240dc844887b210116e65f6854e8b530b0c15e82c08a6b16a48d7449b84e247e221fd0f10991064629e8c3c8307060caf3819108674b3c0174191886600bc2e3863d0322060c3c38ff3069910ce01785c71082013400c92b103061e0431a871303220ffc1368271027a0f143138335181625a45d285ed183e558414d834d2b2a15c47c0865d0866122c28a863f050e20e41ea8907087e53d20c8c02f0322060c13685c70c7a126c01785c703223b9c1a385348ae74844947828c8a6b2104285c01900a6207a1eacf6b219e3ac40b483d48937331c991854f03b215ca0c8c1830f0209b401785c7256221041828019032224d439e928d29aa0a6c61f828c887b19143238a24832300bc2e392b1060a060c29f94871082013438982711072064486b90cd1d623dac4498fc68323060c3c0802f0b8e4ac4182853f290e18d409e919703b616e413681d9248a077c13887131072210400b843d0e62145401982c9078a189c19a8c0b068e2e942f6892d03221a0431f843f13ae27640628ef114be3ce221fc43f093622c43358c1309ae295a24dc827109e126c26b8c0289372934529842b08a910fe21f8a5709ae2b7c1ba8bf48577102c88c4183805e4b3c24d802f057609b413885c7066a18f477392b1108200643f681c5030615842858cf6830709c40e2826d0c4e46440508773030614d23f6c02f0b8e210400c82bb0c7a185c9588ee7291e126cade826d04e2189c19a85510fa21ea461a81bd058a1fd40ef80a111fa24b414d834d04ea0c24b0987ed06f625bc617449b868e340c18282bb005e56f413682710b8e18f477388410c2e006458192b7038a33da1eac90707a9060e13881c50142126c0c18f6f0962437a0c1c2d70936436205ec183017933de420848f26da01347c9914b227e44e476788931ff530d65f58550960715442a38d1d01850aee15d829a8f534e7c9e043d59f8e3ac486b8cf720350aee31a813d005e171c1cf82bb2c56307c58142bb986a00bc2e3813d0c6a25a41cf8c930cba0a1c31f877d04ea09b419a82bb0f520f5261ac02f0b8e18d409e8969073e324c32e877d0e6231f46f9827504da0cd4182931d0b8e18d409e8969192618fc3be92f7082a564c1eacdf30c4e0f5400b951f186a584a681cdf3005d30be2708a28974b45b4605403d807a010c77841a183423e925cac49b185d2a8e5ca8aa3174933e67d0915b094a454a67bc5bb045d33c689f9145093a44da674c019245130d65378c350ec93396074846e8ccf199c7ea4ce187360afa66bc68705b632a6a018228993307748cb4c73827a37a46a544358c6a18ec09e843498db0bb43af4c5b8072020a623cee123dd31167bb8f9508223a2261fc1dd0ae9295e52b8a06987b149c6224c3ba80e3c420d0c1a103463b9261ac64b116530ce4ad8bea82a7054c17582d31eb9295ea5f8a5695c31d24930449b95c2126a615c20d19e130560628a7e98230504a184c0d89122322605c787231d1f0e3ba87c281eb3d347a78f551e9603d47a84c0992423aaa5fbcee718e21714aba948f08e12e7e06580d100611d0e11880a90e852e3e5c78b9f06ea2a72542c37315092fc65d18be306f22b12350cdf9124a1a825f5c1e503ba06f25f0c1450292247408c8332979b51445e6840d08263af25e6d0f9081e3b4228dcce10a362f841a7837d19c12bc61eb8d4491bb23744584a499eda0dcc1c08a4885ab0b547a94ae587222bfa26dcb0b160e283426d918295c70bb42a24add9eee3f147a947bb86d2078c3dd4ad98e424f7a074c0e922ad2aee9f186ac956b0dcc55a49619faa113c778494b920e381c19149358eaa258242ac7550bd5150e3a98934805f2aec138802f0a861b7437195ad1a3632722a1c543005e1ce4a8e8abb0dca109c1388c3324f5150e01786bd0dc61b9455d813d0a862b8c99647db86f6134c5d28b9506ee2f3221fcd6111650ace9498cf681c712249288e17258d0226323864515e100be55d80e305660224017932d0d7e1f6c15d829b07624874ab2843e8fb70a541a645439bb638ac207840d191100be04482b301c600bc19a8543243a30141d88399027a18ec31a8731231e355c49645b99cbe13322a1c0e305660d32044c2b301c6022415dc28f0699022615980e3011248741a640898566038c0178abb04e2109c20f85bf0dce1b7c2ff8d110c2a022480782711a2204f46e3885521e24eac3ed82ba811300bc2a8802f0dbe1b9c0718abb04e2022404d805487ef13842dc43239f7651b215dcc9d027a09b431d87310a86324c42a9341222e119ca3c8c730d41022664e813d04da09c431d8c9310aa1524233846112920fa4044818f1b190ace0718abb05760acc147832307ee2b64b3543f786460acc14782bb01c600bc55d813d04da4cb4608855107ee1afe2df8c9887ef41a4a5c9451273e0dec1dcc4e509be2862191c2b305220a3c15d80e3005e04f41368c1106461e1cb3585bf1aae181c2ef9633232d0c8e31383350aa20c8c2df86070bbe1afc5a392ec8647145419a9069273e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241462c4507997e0a34775944a8247236c97640b9824602e42838dee94ab412c86c907922b240148a982d38c1a0b4a46dca5512d6236a52acaf516c62c740ab8b50948b04f4952924526e231c42d34961969a18b45a742d583e653bc1b0415382a63edc16a8fc68f53192c3d4482f8c9620bc0ff89e292172dbc3168b7091fb26dc31689b8917307dc7ec48a195fe4c0c585487ba5aa383a42ad1c506425692417c64b0f52295240ac1ff22c5203622684431f150ace7608ebb089639ea071c0e3056511a61f284688fa33bc479c82f11dc91ea61038e548edb33846b346a1941a2c145838b0915fa2c2c97288b88d2335844fc465f97ea022a1d4ca8f16720ea45b3401d803a25a463e461b9a7e351a2bbc6cf1749136e35b916c88d71d4c42a44359be60bf21f5d05b09990f9e84d8b0a87632fcc26b8a44832306442904245848a0faa059c269162602cc9d842bf857e2f0c29b8bd2857f14ac406417fa45a415207ad34d083d00ce01980f5052e00bc0bf85c707320d2c372962f086a56720bfc03301ea0a5c01785c707620a3c1cc826d027a0d2c1a4817f0c6a25a48c785ff082a307c1bd8abf0cbe37cc90e86350b8e189c09e88410f52005c00c82bf0d420284729846b03d6133c26d417f81ea0a5c01983b10732403c3748ee7005e171ca479069280e0ebc1388df31082005400c959d243a50a453b8adb26fe33da07ac61b006609c413687d1052618e431985c50dca56748d186750dc60ffc09e8007084e37cc4208e77002e00640bf82c905ee4b2c35b85cd07d60f9c928843b0d2215dc90b81d906d22cc440a876d01ea3a4c7e488198932319a3b6c22728861fa475b8f71203e1e840b4876c902b40747e594cf21b51a463ab8d4682ff1b8c1a6817f0d22318a3e8c6dd0dca1b8c09e829b11420e7ca5d890a8c3700cc0c185b98c6e19e4319813d0cf6463a1bdc6351b8d00ce019837b027a17fc2dc83990f121f442dc878923ca076c0ec837b2a560a3c1cc80330bfe16fc33c826d027a0c1c17f8eab02324b442b5861b291e3b8c56745b9806617fc33c837b027a0a6c1cf85b90dc21f4636d93a88b7300cc33c829b073e17fc2df837b027a16e430dc635296e371a2dcc37b060e0bfc08c8df3006619e414d839f0bfe16fc138826d027a3b9ca03948f0c7a185c2dc88fd0bf916e631e87871fe62b3c663932317fe153c4174575952213844f74033827a340401940c392c23fea019c5750dde1714420804d006609c41bd8ad704da186c14780c3038a1af416483ff03422a3440a8a8713de159419d90a68aeb09b4138837b0dde2b5c30d80c30d7a56b463885b90f0e15d4af281dd2522195a2dcc27106f62b5c13686ef0c36030c0e286bd02b7171461d40c38d7a0e7c17e95ad0c2e31c435b85c5027a030c420801902b61e1caf28acf25d62ffc2a7415ba9d20bf4a038b0306122062061c2fd0c2e501c6388627027a030c67a95e5091a4a4432b81e517d616e2061c51505fa0b241ff813d0aa2151c3e880c316062facacd81bd2b3e056c1848e2310f607d41eb803300aa01e48fc8459245653ac8b4822728861f9c2e7881724c20d045a893811369186e17e86bd2b5a185c2e2948f280e0a6c1cc952b0f1a1e2430d855119a6006442087571b692b5e37792a9107123f617f83070aa21f443d48ad7036e2d5c128437b86f6171409e8d0111fa0e643c4962f0c6a1cb400e896918ae58325cac6791b7d23f61bd85c5027a23f431a873312d2228247ed62f06f5228609e962f053618d43968e3a8a6b0f9c774437b86f618cc09e86370cf619e4704437b827a0dec3c485350e6318d431d855e8a6b0dec3c4878d19820a3c7739223293e318c609905686f704f41bd86350c761df42af437b84e20dec69981c505d23b9c14d839f04ea09b409e86ef2446527c301916d280e14d43c38ff32776323460c453584ea09b45ca437b8dde34c4a4f8ee7053609c41368d330a6a2fb445086ef1a6209d429a8c8d0e620ba4911851518e2189c23688fd0ee62facaf3828d06f632c41fb96128a6b527c3678535277a15442a387d12b36565a699c6ef1a62488c638829b04e209b46f98d7708da107c2b98535191a47e25f2cafd161e0ddc57f4ac7958e0de45f24a0994120f4c2709470903339dc16483ff0aa2065440ac81521523ab48528fc11eca530c2d881690fd2466c043c7a10016021a40ac81514ae0d0c40c88170f821e843f382271ea63a64099800b04a520567fc9141289a205411646138b62184a61fcf0f0ad5030e2a385510fa2030c61f8f869753014ca6b4b998c6a1cdcb00437b939a28d40ff8bd317522e641bd90ae8183030403d8efc84cf079c1334d11a7320ba2639d42b18e530ce09e8c32832314cc0c84d0da3263f82472c56311c90d8605b836086b3061c1ac4941868e2502076c0ed26c533d63c38cd299bb0e64a6c4c05819e59220adc15b2ca108961128db68bcf179c6024cdb8d2a366a61fcd2d2b1d30f60fc92d88e131c24ab0417189ca05c24bac04f19e9099e0ec82668d833d9c36042d385a625d261ac13d1a6d30be3be93648a43336c472852098331dcc3984c1385d245cc1684c039e1e17925ffce6b273d2fd60f181eb17fd218600b886097db0b0c60c82c083430684af14bcf9cda28d234ec11922e61a7415f4ba59e1e) (ReplayFast.packedGroup 6 0x1a845f6877d19f6082c376877d027a1ce4396892b0386079c62b40778efa01dc09e8273012a097c05b820b05220f0435e86b51b82051443184710736098c3828c2288e31b9473282690b46330473943c19be21c143809167020d097eb1e828f2a561b940a28df11e8a1c0413440b799f634ec13986a1027a0a6c9a9825f04fe0a0c4b488910bba02dc35e86e519b6362c2d18696816f09cc140877d23c2221c1e0409599f600b469d8077009600b409e80b71be21d0460f81b70362025205bc077005a1af46bb40778d4233ec0e293c717d6566c6bc80b700ee00b4a798d6704e6221c1e086e51b190f06a4184711c0901de6bc81c519f601dc31a90711ac22e3a03bc6a100aa1df46bc959b17d604f4139807704164314602926b226a0f0478d8e7321dd01de05b86a112661b7c03b4933a78e09cc44380b71af2566c5f58d8d038901de02a877d038a1454acd8beb278e04f495c83350dca37c487787050dfe177c2ee8c0d00ee252c61589329b1b1a8467d85ed027a58f414d935304be09fc1418dc70bca362c2ee8c8d1a2211c485694f4816f1a8467d86bd060e2fb4a4182730efa54ac70a86df016e0a6c2ee95ce9af3079c7774d618efa04f46b04d6780662e3a6a5c13d183e37d2350d40f0b86351c9ed8d672c7a33ec09e92b9082a352c1398d1b1af20a6c9a9825f0506509c0e293c72b36362c174830701161a826c5c7350e5e1a3c6114d79a84e17826b3c5c3027a1df437293db281e351c9588d61983e1784019873a9a9700cc6f985e09a8f03444204cfb8c0a33ea606d2c91819351602e8bf499f733ec69bc639027a3a0a67dd40f0c721b9467d4d0184d6491267dc77f23c233ec3b594b30ca21eb48f58299037206cc66283f499f70a6464c8cc38c0a02641fa4c998efe19fa62ec5b7198530762e19320901b3dfc4068f7d088e3dd2518c5bb05ce28c25fcc94d20d12b0692882f294b7296c60e8ac117f130fe2c7858b18b911beace83cc831f063c2374bef846202a41109616976b06ec9a44b8383920acc204840f21c6112c78c491788561ebc42892a28eab220c0e8929e8e0f054419c89168bb31dc4316952888df0f94a928c9908dd132e32291cc86f722cc41887b710b23f9c07b418f87ca1d543b190e681eb03d42134135a7ce44440a4402d805a106483f8135005a1064870870707e2025c025829929e6170435f93db02020a541838cfa826b00b41488e4c822f0d24003402d822e00b49ed8101196a392a08bc299005a4f6c08081170efa16fc0178635176a04f44b490710dd9045e2df8299005a4f6c0809407005e47e2016c02d027a040414892d5052a16fc9ed8299022e1b6c37081350d7a2fbca038ddb1c22043a09ac6e10db616fc19a82990b46323434a839d1fe62514b3e8bee822f041414892d5005a0a5414c826d066a03fc9118d79293e045c2d18c8d29de1b3c2b58f4903c635941b795e0822f0a6419a802d0b7e488cac1810501fe0bfc1838119022e37fca03877d1a01045e19a802d060e012c17f81191af20a642df9223020a0e9c09e810105224b5413693db01fe30fc2fe865f1b924fd45c78b83011a17fc0c7837b0a9900b619a93db020a03fc08088c323d63ea408b85c109964b541d386db1fe204d423796790bb219540168bb1a6ee0cb434a85a6805b041407f876b03e6298c32a85d9066a37246c5802d25960a542d141358dc21b6c14c81351a6e35141cc81ed1bb632346fa86b7159229bcb388bb10c5a125472c4d459c6a3c4a69bc39d18c638d477b44cba3d6230c19a839f2736573c6138503099607cc09a827500520e7c2e086db0dc2202ca8f8287127a388434a832c822f04049ed91eb11860cd408292232b06140c08b93db074e230c69b81bd0aa134de19a8d33a93e37c208bc10127b647ac46183352446560c2818d79020a03fc08b8d010efa041408093db23d6230c1d38fa9282e564c3ab4d01a446527c6bc921f18c6372267dcc8d1c9533de60f8df099c3183412c44cb89964c5c2644cb5852a001a1c7ce1f071e32d2654c5bb195133066528daf28aa112c6cf4cb1994a113c6d540c7807e522c0634c91a1f643a422390f698fb1134b1c45db8c76181c2ed877d0ede1cb43764c59934628345738b0b161a2c0404091d2987757c414d4c39a416450a613cc2d1d4d30662a0926e97eb00e46e54bf399f6347216ec2dd21392fb631c802e97a700cc21941a583f203140d240b7852202dc8624bbf8416070c09f8141170527ee4fd838314952e9622390ea95973e548a782f11ff917861058aca8b8f171c01741638bc247c2039c07302c52ad68ae8ab51e811c4634c87110edd2e662ea823a971f49742cd85bf282a57fc4b48c92970751d449043c185220f025b3c493095244f25abc70516731e0439d4b2b8dde58343614b13a3121cbc40543fb995e0fea55ac44b226113665d78ba317862efc26c896a951f2e3c547837f15692c1ea688fd4856739f41594b0386162c4256dc73917310f06589827286cf1c146f840b7816e0f04311836695af112c8934303891a0c0a2cdc59b0b26181a294cb2b15191486110807500610c5e2908fab24c62e0c61c8c27186e14a43238316959f17241e8473d827a1cf2561c13d124a58aa55fc2eb0a892a3ea3d8ac294ef113489945038a06545246dcc611922)) (q (ReplayFast.packedGroup 6 0xc20c3c1870ec21d640d880cf04e21cec0f8c39b07322cc46dd41b19a7606c40f886051bf507c63ac8271030e38ac3b380bf1bb60d4c69392190dda011c0f8883f0fd646b416493d483e30e640038e451cb612b446d41b18eb209c49a741878362061c05482310ed607c43ac839904be09c433f41b183623fa40c3876712ce0b2407980a907360e640678b3102024aa468b8dcd18d2092c8dd41b1819e026a0c3c6e5030e00b40798e2b0152033c9548ddb1a4e011c3cb87e90f42093c0d88c64849f16f42078de4836302a41cd839d0732323453786bd166231a20c3c39f07321b9437e86e524be025604a8101030d025604a8099006609cc0da81af198a1d643b595311a750256136826b012a4aa44614187812a4aa414c88c3012a012c046809700d63ec409e85cb17ee0254046820b0386061c8be92a9049d0256954813d009606c40db8265012a02345d5809722fa24c4035876b021e376c67285cb09221714a038e1084cb04f414c80992abe19241cf839b006609cc134858d0b3a4a12122c7710ef20e2210fc9e9260627720c6c51507862daa0bec283056904166089396811b32d404640bba0223be2046c3ff005a040405d808d1f82406478590a90b6223ec80940ff9a6a4912047d0ab1fae3c2a046c08d0b2e0a44969408d811e02ec080829125a6162c046826d1082392a046c10105224f3c110808f011a15dc13992d30b161b3c0168b2b005a0a647bc9406811b023c110808d020a03fc14893cf18ee00c4969858b0a6a084483693d1046202ec0168299064e07cc45f818d19aa305c7bc855102fa0f4ca388a0911ca42c20bec3172109038e07187d71501038e09593f281770a5405d40bd8a6e525a05dc13d017a04140808291011e02348368335005a0ffc377901101c60b24b1086b7043e05f40188273017609942d385cd048a1d5c55a86131fde3bd42259008843f087c01680e3017a23bc047808d20da154210fc0bd0202230c0478335005a038cb108840820f400c24c8f5681c70cd401686ef2022490c05e810502020a44047808d20da03fc6468c772b963d24631803101c6230c6d4850f02922d841398fbd01761dcc0c881071e2d038e19a802d24864044646808f011a041407f8c771e92040414886cf0dde41b407141078eca4c0cada40e38292038c94e855081c757cc6f0938e817b09b419a802d01c602f42e286ee817b04f4047808d20da040407f82990c7a501c30b88410bfa537c2a8821f017a36c2071c13d04da041c19a810101fe023c01682990c6a18ec56d877d2bf224ac66986bd0d6a1cb429a80e318063232083c13d05220cd4016829925a6162c2ca81070c791db64d18b0b161a352457343218ea60c843b6450d8f120d242864c598d0a503261dc03318171af40f38e028da31df4936459f817e167a1d4c78b232e077c90b921d0cf204f431b86390c66302c4b4854f0da24c241d446d1827a1a4c27e953a875318e42a792cf027a18dc31989690cf236fc28a8cab066a18e433c86270dea1c3c83f8bcd0a361b441d4407b801601ec8cd4c2b9d564b42611c0f3125e015c4664bed90b6059c5f64c0d8c2e202a3e6c5bb00721f325f6c79f00012b560168419264929ce0168419013129be207895c88fb00cca63440b8b62325c205847c92b3017c5fa494b8d9e59723a1c743267124ce68f924b190d1ff68db8065002a099c0da8a628e6b1cd41c2838315fd1cd65408381150d192e3fe88250715172e3b490a500ee54f439a80cf12661da4b1e801d0d2e01dc09e92b912961d4c3b1933f23c214540d981bb2a0a1d947b186bb0d96192c5398b7914b229bc2148779078220c44428827245e172a4a5c0772c191cd63b487349267007403b81ef2cb9211e0a2926a8ed3211c3b4963d1919211e03b960e8ed3007403b8e028e6b1a5c00e8e4a8dfb0fd414d46a1899a156e09e904f2b350d6607492c2803b0074350917d01320d64aed826d26820a4434b807725721bf4025809700d6211c3d3855a820f1df4b3695f8803b18e4083869700ee00bcb1e86350c7604f43be95f90e5a007414d41078416033c39a8fb1020d1cd631c869700ee00bc09e8ada8dfb18e434b8077005e04f456d8e808d4300cc06786a10e72251a350c13d00ee18ec31a86390d2e00bcafc46978d2e37cc34b92cf0066033ca7485e08d2f11c434b85c91a8d1a5e23886971af2071439a82730b92210400b813d17d656646a686a1278e006483b804d002a1cbcacd86fd195e56341fe46fd80ee1092350c5c90fea11b44a494590d2a4e5234bd2a908e1176e0f78ce688e307bc03b8ce68783192c13d40b79bb632e46938ad51af6391203bc07704e233ec3508077019e02dc69d85c1027a1b9435a83c1127a30ea1e0c13d0db61b9435e85c1101622443828c1f0bbe177404c8cdb265a3f3c580425f84d61da20f7c7532c9902de05b81e7827a33da05bc0770e8206cc0dc80cf19f634ec66281bb0a2a476435092b924ba1df46f891db0eb6079c2c5825f053611b40f780b684bf01dc3a081bb19f64ae406789070a2a0a3ca958c5883cf4ae467d89070efa1a8430385dd016e54ac4ac40b789da1bb419a932d181a1bf204acd3b0c9101de03b85bf0b82476435085bf2ba209ca03bc6a119f601dc5f6809500664f5c69d85da812b04f403b863512d2) (q (ReplayFast.packedGroup 6 0x9ac08c83210d22088c30f817d24360a6c1a481c722ca0d8427680ed01d210fc6474691804a19dc6a0467f804a096c14190b48cdf0094016800724e2045c1d7836114c503a623380e900a6107a2bdc3bb0c7911062d88ad28837009410680d112510ade00c82b72b4d0e7e41088250fee1f9c11482270af6000c12c439d85d6010c41141df804a1ce42e081de873731f4894844122910e6642493fc871f1014a3043538b86177420a8606845f170c42041ed850e4b420efd071291e30320c3cbfb04e5043e106834c81f727bc054c1311419009607d80a9079e009207dc10f004a03ec054876b0eb24b3c33f410f804a01340288d1a81f70094a0780a99a4e02a401281ed1c561d9c20a84cf01f61d5a054c353059208bc9a881df030e0ffc0878c55015234ec07994cf1ce24ccc644410f845e4d440874353845e077c1a980250ec21d646e7435383be08bc9a8839d07324f5469d8c8d019e23ec6cc422f83be4dcc01241f18b6e08ba0efc1df00f2346c0ef807923fa1dac3ac80332a61077e0128c79011a106c087803326a1043e0468d3a81f71d640ef9196816f2574a488690812b0de44ea4025816e38dc0128ddb1a4e28ac054402598f2009413680950cde368204ac0fb066a03cc1c780b7004a02a41188399021e025417e85a2812b0254019938a812b504404a8eaa821f0cd41c78025016e0e6c1ce94110d2a0b1c0198ce881f702dc19a802507361dac3ac81df073a1d9c07d80bf021e50449fd86950d7a423489181f0821f02dc0878352871f0e7c1cc86fc86a70e741cc89a4821f0cd4a088335073a0e646468c65021d03ee19a80fb282100960128ddb07360e7c1c780fa821f317c6348c6106a202a41cd839d160503ee65c810e804b02dc6ed80a90df60d4c69380fb008e061c6538cc919423334668827305da1754343824d004a348a37dcddb07360e7c1c7c0bf121e514c1c742db8532330a05bcd27198202a41cd839d073202dc0878cd1194e0d4c65082db0df6329417f830b1ae62e1c5c2837700ee2e3237dc0b71982043c6688ddb0cde314471584ad1899187630c9070816f33041cd839f016e332c33c861c816f02dc63c466f8732001a05bcddb016e1b947158c4d095a391205bccd31c7e376c2de80a9008e330411587e90f4202dc03c83f51c5619bc65884450e7234c46cf40b7873a0e6c6888cc119aa2c1437d82ff0d02502c05b4cd5873a0e6c68880a900f20fd46ed85bd073e0e641e396032375334e2288dda99970e7c1cc802d0535330605f8cb9830e03ea47ac5df11e91bc662b86f098ef1de4a784c65811a0bf404a94a6983701a470d808d24e1305e209825298230a6450f488789f6221a601d4831931235e46b88c897fb08340de476583fe080c4ce41818eca060425b849f22a92fde78e819d21712fd67248dc3115e12d48ad4b75a25645442258f3895af023404847bb83121eea565c7f7100e1a1c27c48dba3464b44210403791b63d4c01b8e9894df4cb45a34a698c8e09f24bac3470ad5242606785e0905f174c20385f48fbf169c4928c9d0e7d1e6643888c485b30c746ad4011a236021c79a879925523e5422991472282460400c804d2b323a9c7688ffd07fe44ec0b485b7021a12645ba8d4511720b6481890a9241e00423cccf3508a6021c8a787991f2a451c958912f1ffa44ec8a08685092e1f7c3f38871118a434a3efc5b320251e6622980870f321f7c4178ffc8fbf451c89d8ed1225e50623ccd1410f3212c40b48453010e451c89d84fb1ffa521c534810b00211e663cc90d28d6744bc420801700323a92223c5b727ba2192169c5b705a5021e3ef9127088643e48a084472826453c7fe85b725fe0ffc3598f95159612c44848ed102d2010c44f93ed010e1fa2484c4472826453c7fe92ff0d663e5402191610b160ffc20b911b105e44ec48484bf1c46434c8a791b50fc21e448e0925b20612426258848d121241ca359c1bb1c6e1acc0bf48b985ca4fb2417c5b70fde227a223d127088e451a177c10d05de511435747fda222467c16147f9892e532a3f7c7e710e20bc462c47df95ae3cd23d4c18712e90cae1958bfc81ff04f407f417d8c3e05f23b4c1870ff919be01d8a6e86e30e6c1b8426783ca099a1dec52d07790c863b1832080db01b4afe462b866a1da20c4c1892ae5171e41785630f5116260fe88b886c304841b044f1805a02621ddc6370b8d086e665887d23fe48cc28c8d49110622343bb93cd0f364fe48bc862b0c8e19bc2d588a9043617543fc87ef01ae3f7c5ee83970aa622143ef86c5089621d427883bb0b112f862e08c1a96c3338c8c5490392062f8256dc13d1dc52ad61cd93ba944f16ec66b4a098b5a1aaa4f4c13d21dd259e2e08f3c911f0794b3c43bd840613841de474981b205ec21581a50f9e214443a845d0e92223a4aec1f703f207ec4c049319ffa519c7f2492b95ce2a045068b0d1616191c0fb927691f71cd45a08b0f06fe2a52472c5ff1b2d236e01c80431d1122fe1a5829a8faf1f5c7fe85af1fa91f5e2d885bd21f11d960c08cf88aef104c8bb924b12b914d60b68f2c8a1f0a5c0034507a76e2d1a248c16d17e90f4e5248a2680cb52146f6806500ce378a18bc231015250ac03680711bc5099673f8ebd088a3b1a127ccbf1dd65434283424ba67e52cc44841b18162) (ReplayFast.packedGroup 6 0x73c65d81d31bba01442ac85550aae154c3598841079e164c08f8c29186e30c42418358823f074c6ee816f039e32ec02888410b8615642ab811f0252309208fd1a700a20f3c0c78c5724a22e9427f811f04261a620e9c16f1c8e029c72081cf197634a41198e270886384c27d94210b3a49946798cd9113e0ffc3f4883d03a607542218e13284216746c041d38886384ca10859509f6481c13b80e5090e38b45698e5b03a631ea119c0472aba111c1768dbc83ab06540dd8cf31b7a1c7c1d68d87103a110c70941d38886384c0808c7282df029c7208e3302de11346ee416f839e32ec71981d3014e39047238e2d0e3a45842e18e3902de07546fe86d518f507562ab85530826139c437885d113622dc8c241d39c8e12a471641cf814e39040e784531c65073e72380a71c82073c2288ddc839f073c71386b30896384a0e7ce2d092e557443287eb1a5218446de41cb8ab2155c1f1416f8aae154c2038d7f2845044e324925e81f3487c92940dfa372508a053c271197636f472380df0a8600cc9678d2904da03e471686110fd220f43f0884b0aaa35ac6ee8cf3014e12b472d87bd1c2631ec71386192356394a07cce2d01f212b46ee40f9824e18443f4887304da155c2a98ddd09d618443f0881b2aba1f9c40b88710fd220f43fb82ed007e16ec0e581d303aa0ed472d89051f1e1ab42c38d6b013e3c8407c837d02de4bf43d540f98fee00fc10c874d039e072c0e981d5013e095c790837d06ee1eac07c87b30f5e044c8ff878f04fa08cc1a047ef8b761fba2a1c03304e24b3c21bccbb1c66113c6ee40df84e2391c06f8cbb086e384c2228ddc81bf391c13880df086f09b40798cbb1ad634a46de809f0b761aa46f98cf281bf186406f827105220a640178c6104e231a421b84f118c910de1388c650c320a6413885550aa63594a0a85430efa58ac21b870329b62da2632cc651a5131a6694861901be0a641388c61171e31967238cbb1b7a37743f68e390c221f8c81487931bfa468c6a98fe31c5931862ac85570aa60234a4e90c916c6567c5a84c5f8f0e487a185c40328450b362ac855700be10141ee42a586160b341524ba5891249442a08de894ef29dc5d2910898af31d42444bc7810e4532475c8eb17462e4c1bb8bc698ab37140099114837b09ac88381bc98a30814a834095932e02544e141d1906654220bac08103fe220444187c722de05d40e8836098971454a8e4c478d96531a5edc43f084501160228bda984f10a49624a3d984e28f419b8a2e985b2a841ba8b92984f0cf419d8b8a886f14143818436981b1dc496d47df88563e22249ca69240231da083c107092612ac7aa45eb8e024cf224ed33f0bd61f7a0c0c49d03023e747cc449d830233e47cc849d1f351bc677f84512065009601286f08fbf00943ef48e5804a2392082c0250209302601293968177009405d424b804a092a032c02500c92ed60128bb497f700946c54bbf804a2efa1fdc02507f52f860128c26979700949a44b8f804a2e3a589c02516252e360129510816700940594b87804a311a5c2c0251811248601289209607009480748e3804a238a569c0251bc529d60128be08c9300943244a63804a3ca24b3c02512cd295e012966094570094b0349d5804a4efa4aec0251b2924b60128e3492530094b114437804a10da487c0251dbd1c96012872491ef009477c4891804a3722430c0251ba121560128e2890470094821480b804a371a3b7c0251a111dae0128db2808b00940224767804a33123b0c02519791d660128cae8e4f009464e447b804a11ea388c02519251bf60128c848df7009464146e7804a31ba056c02501591a3e012868e8c2b009430a4699804a360a0a1c02502851a460128c568cff009434c467b804a312a33ac025185919be0128bca8c6f009449645c7804a22422dcc02510151416012876e83e700940f944dd850e539226acb4709ba135453a446188263b72224c025035e53340da8044887f10940a64223804a088c74743d1804a4efc0138eec86f70de47b5436183fe4c12195c9d70c9d0c8620695d8863f468ca69958285ab081432280d906f6238215cca572899070e2248bcc836f06dc107867b232d06de33c8639053200cc14b809905aa0ae40db82d5053200cc31c829703862d3c5998b4b046a46841bb8335250223dc59241c38532026433c8bcc836f0b5414c82970b8e00cc04c86790c72070c0db831f027e2f3401286330c6e0a6409e896919561bd433d867504e218e40198627169e2d2c5a290390bfa14c435185050e4d0c7e14c809905732f3499b8235a6ba2d3c2988b4a83870a640198099038616e4012867b0cea1a3c11a82fb07e9070e13881c50572070a16ac299006618dc1e642b9853200cc31b83d10c66414c0d785fc82e7557ca4a40ed83ee05ca074c02502320bd419086910dce088c33f866f0656187c0be80ed11a6014c8b680e90572076c64242b9804a187c15c831f05a90ae601282f503b20ebc14d82b9259a218413440ed804a0cac08c82f506421a440be86e70cfe03b40ec81db075e0a6c966809a81db046417a83210d220cac0be86e70cfe19bc076846108ca107c18f84ed22c90cae01286e705ea24b485a870506550c7e18f831d251243b2195c02505ea0464190832b216a215438840ed804a0bd4373867f0cde)))) (q (q (ReplayFast.packedGroup 6 0x3c600e80f0838b04f432641c1a3020064685411f8de618a2087c275005224f2078c0f1268209ac078939526821c1409e86bb021e42349588f4912aa3812087c77d23c203c49ca94870d7a1ad43fe933b268235340c287050d764ae45fe85cb0dca047c003875908de109c5e6810e81e303c42e5410f968e3c7a078c6dd027a1ad435d86bd0efa043c078893d051e14142e3834d0e5e08fc19940f1821e1af4078814504e628ac13440f1821e1a5c078877d23c204f40e2872f10aa25543d68f1e821f03c437286dd0efa478409e86b50d761af495c80bf019e034406580a7021e0ed4764834d27f64f641478d3f0f961db2087c0cb0dba1df48f08a5704d61b9405386bd0d76033c078813d0d6a5414087873f10aa06ec0dc8955127a0f4430d410f8efa4784a8286e50d2e1af435d8fdd01961b7452b826b014e03c409e872f124a070408795ab27f629dc52a41c18eba09ac06580d1019e04f41478241069a00c411f87fb0232070412f40f1a57203c43ab4333838a416c7328332821f1cbc35e810f0536029c0e281450bd5043e35e820b019e211c2f540f18dca1b743be91e1027a1ad435d86bd076a0d3408783c712aa24f49648a7b07da1a5c14a884701e220e476286a0878f1ad43be91e10dba4b2435e86bb027a0ed4087834d0a0a171c39783ef07e60a54147884701e21c9420d83ea876b4b240b086d9233e24f4a43850511f20cca1d6c10d23350016002881486b300148b1430b800a477a166c005268509de002918c84cf0014afd41d7800a4d1a0eac00503ad074e00287a2839700143d2419f800a1d3a094c0050fb9047e5158c2e8223255442a40df9fea20341758d58815722bc7248bf512da3e82053c271212d024e75f8edb096a3a2a037c6eb1bd61b3c60740418b821a3c2d3402b819e1542002ce2d1a52001463d802b033e12bc207816902510016002806b0aba0102015c02b033d00160028dfc805700ac6798041009e01bc04981b528d501be020813d0236013c00280ab006201bc6fe40938082013c04981af28d5024e02080a70d26494c09e804f03e648b448c402b99e604442078d29023e46c441b881b1096029c06f85c1012605b4020804f000a15642aa8557027a389c6fe8da308f211dc01585dd05f600342c386811b0e099c21885a71cca54cc709411f812604440b68041014e12540ea40df812604440b6840f1a52037c02080a70aaa155c72b8dad092a0bec8d888371036047c23c411181be38e463d80df039600146fe84190221072e63d802d1c71044663d8005271601ac6fe409381be0104027800502220ffc2078e391bfa31ec035802d0125044669480470222389a094c5570aa636148d841118aae154c24a84e90aaa155c436886f103620ec23b857d0791037e69480df0592509471340df81be01043b4810124e1037e63d840d0b5e155c2a9803b01be0f2441b883b103621bc274816d0222010405385550aae34bc689847905f6047e0848d38822316bc01d83c92a8220fa06fc4951c4d00162ab80050222067c0e580df190217e472b40df8222072c0e983d71b8a047c3c88837033e01040538e2d1c7231ec06f85af007622b429a8cf3094e368c08d932f1c65037e0e5819f022212bc09480df1915072e0888e39033e38b420081cb0b5e0c2c3c8889519e645dc60d8d5283ab129c6d38e851ca1072e716819f022212bc06f8d3d033e12bc06f8401022201048d888370f22072c2c18d5c8223029c08881d50d263904119c67903c30784119813d12890786ae98c7103c108ce39685b883c325142e0816f0b4d07560028e268223001471381d503a6029c3498ddd0886384c020802d18e602c40e98ddd027a01241eb80a70dc21b6caf3931b125a45b408841d583a600140538ddd1c5a389c63d85b508861a4c1668e130f2220dc730844d19e61c5c71941d3814e504c0204005800a067e02080a728263772002c5590aaa155c71684950802074c23c8477000a067a0e9c5590aae217c3ca884310760f6c1ee85791a49073e17c93d2833f002c2be965307b904462ab85531842155c2a983c71861010665d819f03aa155c0e98e270aaa0784053804119e6073c7378d87022211e442f885d033e154c71684e7081e10041ff8c7b249237f20f0c19f092a38b2020ccbb033e01040eac4511c8101060208e2703a7067c1e28437033e029c65d81d3088a384a0e9c6191ca6009c75340419976067c02080a70946552c3ca883b08a239042e281cf0e72111470994070cf238e40c78e2c839f067c1e28436833f029c6ee85c91566073c65d8ddd19e607540e98cbb1c6654740cf80a70b92154c5028841009a31ec0b48e2c83a7029c2e48cf30ab24604acc8019003601347168c7b02d2555471386930d66342c709846903a651cc4a7898483a7029c2a8873903a5075605385c919e615642a981c52302566400c801b009a38b463d81692aaa389c34986b320ee342cad7846914c9074e2258e40839f029c9548ddc823f508c08f8c8a80571a34088802a831f10342d783c881bf100c06f81e082df185c2dc41298aae154c0b4840907c2047e2ac85572a85029e72380a70252047c6794129896238b208fc1cf1976029c0b78e47023e5314713411f892e38b2053c0a71c82391c08f8e272aba206c45a86851a5223146de411f82de) (ReplayFast.packedGroup 6 0xf7423383fc820b06d402780732a564f9c0a49111035e150c6eb960b03761d5c16b814480e704f425b81050cde06d40d78543026a582c0dd804f024e0cd408d814f03d6045437e8347280a01cc20f932d09da2d1c5608a5a8237041436f804f0cde06d40d78543026a06ec0f9811b0b2606d40d781f3027a013c09f895b12860a6a08dc58b0b2e17fc9298dfb03860bcc5a241058cde04d40278dd7027a06bc0da811b0b161654365918f09b20414056846b089217a41e8446b8b2e494c2c581b5035e150cb05813d03761094235843f03861dbc1798b47299a0b5c5d7410583d6045437e8347020a01cc3b7846a89b304f425bd04f027a06d402784b6823704f40da804f0236413c25bc08b015a563422493e68237033c09a829b0cde4bdc0da81af0a8604d40278dd72c1604f40dd8335096e48442128323023512de0f98e9704bd046e18a895b023612dc26c466f836a013c17d80f12be61b7437e8593869a01b448144b7896e33c20a2cff9219e3b3489f914519e244dc01c8ad8826b013c0a28135028a04f402786cd245a112498d4145809e375c09e81b50cde1bf40a281490b260a5c1a682712ad21b3c53585fb00d919be14c81af036a19bc17d82712c1606bc0da872716fe181470e8a6314dd1c9e09e81bb009e1c9c91684488e4f1c9c1e78c388e4f107ca0284248e4b1f6c47541d18e520744465470d8c722f4a0efc67903bd057e0af8f3a804b1b2c01240af802e02ba30dc70d0c351bce30284f0856f009c15b417d8cee05f22c9c2990b25041608286fc8dd7180c47245278a4e1d2236cc5c117f5168e19a85a28daf2efc86246d3827a2ffa361c2c918251b0691388ff115602fc8ff931304e51a863168699a61a4d52346d42f18fe1b5c36986c087831dec93a88891066158c1e0465386c2035c1478af68ca3287c4db808116991936a9b8b00835b39d41c19359035919260c282ab118102be01380af1a1d18c62dd85b722a1188e3168c0c82e704040b9418f8b5e063a031d02100c6439230fc155255d03d68cf80f487e7187c3118636855f0abc6fc435f87e62c8a1aec35d1d522f6419c8b2116220d7c54146298e76154230dc26306d517e62fc8047007e3c722fcd00b1fa9119e233813d0d1e171c36145eb8b921a540e245d1811a486a2e7c6cf0556219ca16829111ea490a2d3c6cf12ad164e3298651262105d62728175244915ee3ba95a30785159e393857a882f174c99540918ace4d9c2bc8417011a0134048806701161d5c867457d80d210c22bcd21d000d159e9ed804d1c5d0b3e7b5948d05ca0b3c7d9452596022ccc58a8525164915662dd82e727ca1f320ebc5cf0ba20b3202dc05900b6075a218cad7012d0ae6a2682b91fa502ee31d86350175108e3c185bf027a18d40c5855e87ef011c4af418f881a45dc9bc818e865300cc14c8d02864f04f439b87390e610c062b58c8c85a3026c5278f6484932d1c85241ed95be09fc88141e182aa4eca0c5c1e10d6a3b9a0aec97502ba062c497949c83631564757414383da050c03891950bbe4b441248329064e4ef414783010bbe01c4124815902c207b48ca81431eca0b4411083f7160a1bcc096966303622a6a1fbcf65145e28d41fb8423086107b60a18071232a177c0f682490aae0c9c17e41b1973e566a0a1c5df00e20924968828710c604548ca81eb03b60884148829308fa050c370846f03623c3c0298f0883632e7c5e5414380e2177c9688291052611f411081db03d6465408a8249064e050ca1381b11e11050e0278b9f05fe050a0d8c11500e208840d89427232a01c42ef92d105220a4c23e8e4a8ab30ffc9f48cce85a30b2403892d1050e155c2ef8249064e465416845578bbe088453a4555a5f2026c7b54553a46a1a4213bc77104ed150e08087668a6b2ecc5d68a9d0856149c89242bb9d9e0aec8a345338ed637a227fd61b16e214dc5ad44e985922c6a273d4730065130e3c087390ae112de5b39139092e452a25ac71d21a1055e50b8a151416286c6ba8157141d12a6510862d143d121e7728f7708a23e5a241c805033d11e626b84c288ef1a1c02391d088df1b6c496804088d31e9ca73945c888f452438f914a888b0a643028099066a0fd221bc13d1a6e59740f78631172910c65e78a28884712ac25b90b288372a4c545898f1522081c9734403806609ca1f9ca1106762c421f7d43523c50fae5c18f1e87c7564c34992c887c32c045a78381166502a607189ef015228621eec4230b922f6a1edc1b50f510f46535834c879311347fd41b1809e06c21cdc39b19210f1ea43903a876b2c2c1da8b0907920f445878531078d0f463be80f124fd0f261da8b0916162c345738913150214cc8b583bf10fa220c4d191ff111a0f2458787030efa0a5457f966511420ccc2c88335191a17b46318cc7129609344aa936887932c345858ae70c8e2a040fe8b9c876b2c3458584ef0a320f241e88b0f0dee0ed21e8cb0b15ce2a041df89a30c8e1df414a88a1066633fc382862728b50f265858b0d0eee14642b38883111a2b9c32383c7161e1df40788cff23c6189c2f681ef1892597457e83350f36599414a89a2878f2c345738647127d0ed6298862d150248848b5873511060a3c446922715cd0cce7bd8333150e0de4591433386fe2a12120c5c10d22181a11fca5123dd)) (q (ReplayFast.packedGroup 6 0x38345b782b5136e0e840d3834d15264ee428a81aa831b0ad44db8a1f0306044458682d7167e069c54981d10f0e287c0c18111161a0b5c59f93a31056222c11e8b5d0d4e4ee460c818c85af07441a4878c847b060c0888b0d070a0e0454995ab167d07460c18b5d02222c3450f8b6f077a222441993a3167e07441c295ab1525074650f818302222c345ae83bd111220cc9d18b3f2b561552088c111047906ae0c18a1f16ba0ad44db81ff112e20c444283bd16de20ac445882d10d642142a08b6b07861a8c62f847916c904465ae818303a22dbc0d581111526287ca95939d167d034606880cb128107460d58183056a26dcad48b3f0eea0b5c59786f9026a0bcc19a86cf277a1a8c0e842f383061be4ad48b3f0eea0ad44db8a1f03fe225c415888b0e521a8c1a386cf27790b5ead4811115260ad416b41ab82222a4c0c182b503562cfc1bb8b2f047a0b5e324829a847b060c0d58b3f16ba47ec11e8b6f22d224ea11ec1112bce2a4a0d5c1112a562a4a088c183056a26dc50f81ff16ba06ac1c1837d167e2cbc088828f1a2a2dbc57b8b1f077a035c441888904ce45bc0cc82f28357060c5ae853b143e0ad44db823d02222dbc1de887f23ee03140d5423d943e2d740c182b5167e08f459781ad02f62dac70c829a847b060c50f8b5d05ae2cfa0c1c303167e2dcc1808a93143e060c586837f0aa9060e1818b3f16e60c045498a1f16ba0ad40c18b6f22d24a1c1e08b2f066a1a348fd418396e61af45ae82b511262dac0c18c5f16ca11d461d823d0ca202642448eca83072dcc1808a9316ba1af44498b6b0a460cd41818b3f143e2d745b98301152604b415a89b703fe060c5ab8b2f271a0e9493e430396e60c0c1808a9316ba04445b7852f22d20ad44db8a1f03fe0d2c1948c0b169a15a48b8865286530d2c21195ea86072dcc18181db03b20c045498b5d02222dbc2979169143e04b4586855506f22cbc382924526e20ca458f833907b10ca61a48f4904da15ac2f18c2e86072dcc1808a9316ba04445b7852f22d21e0c50f812d23ca0cd41a483d9163d0c0615a89b7143e07fc5ae92b916de45a4180820d0f0657bc5b585170ad222043e38303161a1c1cad58b1e860754ac180d2b916de18ac5ae896f167d0bce15a89b7051e591c57b4111832a58dc5868a1f02222dcc1c28554822358dc0ca95bb143e2c343c682b5136e04f4386855511aa0de45b58b2f0a4e1c145ab811116a50ad615a8295167d0b5e0bc81ac856b51cc5b79169056a0e846088335067a47ec58686cf0bae2dcc16b852d16b90b5e2b1916907424294934833d23f60ddc58685cf165d0ad64b5947316dd0a860fd851d0d1109460bd80c503520a843e7874510ea13da11fd4b1192e453211ec6c90b4a163c2cb965d0b8e257470a8c3b282905d65a78b2515121f0c5994015802a007c11e895682df19143bb9388829f006c01941499a160c0a028c2510581006e0b7814f011a0a5409e817525521714136827105223254a4e85e12302005400c801b064e1ccc3968635248a08fc2f2813500a2434200dc1752302006414c808d04e232542e2814f029209b46388ee72c5e1cf421a801b058d05d60a4814f0ddd05be0a4808d084d053e0468149084a0ca40a7808d053224240b783bb0522468c31e83ff07aa09c414a8c9526e22cc20b7c13d029e0eec0a486352b8903ee07180fa829f05240468425029e04f4396873302921d64ae4414f85321b7437185668293053c09e81490c2a1bac0a482991605053e0a486e502920a6458181490b7e00742ff86df09ce24a431f814f0532026c7b595bb0bda189c14a943d02e9053e0a486df0b7e17fc494863f09ce2b0c28a82990c2a04f48b6801d0bda09b431382950e1214020a4c2b502de1d6c3a98149029e0a5413686db0d921b3c64686c3156a2f9484142b5829e16fc14c948e82eb19a4527416f829e04f40a4816f2be629d20b7c299029e16fc0b794070e560a440a4808d052a09b4313863d18e23b9c30b84e702ea033c2f086d3293a37cc5b0830123f105d62f682990a92496466384e9056905be0ba86190e5605bc1798149029e17b414c862709ce0b5a1e5d2d1288e21ea179c0cf128d0b5e3f682b5906a16620efc5ff14e905d60a782991ac9053e31a832705320a440a7813d126a255415a414f8c6a04f42df85ff101505260a48635027a1baa0a4c271011a05244a38291192a52742df826d053218f4a478ee7148a185c2dc830704a230ac2b5414983be04f414c85bf011a09b41838df30522107c43d85dd02ba09c464a873d1dce09420a2c169278904fe0fc80c50c4504d609a813f257214540a48b5b0a3205145ac4149826a04fc95c85150a56147c5b481458e0600742e591d92966215209fc13509fe14549dc4135826a1594546853d16bd04d69b781350a722d6c28a956c826b4dbc28a951d1521046e19a817480a30ccc598830705fa1ae4163401b811a109c2129579023652f400d80c90b4d006e046801b00a20f2ca4e85e48237023414895cb084a109c2ca858d0b3a168409a811b002a01441fe8ceb0c4a573209ac5952125046e04684252af2169a08ac2ed19510416ad580e90d3901ceb0581af036a013c6eb80732a564ab43c493e70dfa05246e085432222041407895f30dca1b7408a8427179a179a08acacf0b92) (q (ReplayFast.packedGroup 6 0x49c14387612a6a1a3c01082c70aae100c3a182fc824f170436d82750052041c2ff86e10dca049c0f580ef05020a242dc868f14ea34b40af84cd1692050a0afc291080615cc0af41278dca0a3c2e086db04ea00a408385ff03260a440ba8a75231232341418693214a3ab4093865d0806057c20a94651b823d947b18c6682bf504c20f41278b821b6c13a8029020e17fc0c9817523121a4c0af81272b2505d613a80290d6e136c1118656824f041c14785c10db609d401485ff03261b941488a75159a3234141848508062e7c3b99082820f13c414785c10c0e0a4437082412642355c083825b0e1e0a340f281eb1182480c8468cb302ea503c09341758b824a04a0781c2820f13c414785c1052213b4083908d058e502400c951b024e070c94041278dca3ab47b1818c820f1b94278828f0b82181c2ee829124ba1b8412093211aae09d401486db03e63ab48528127003a1b6435e8703031a0f8c326809b13d60b3c7b282eb020d049e37290a509e23ab414785c10c0e17741488553024e0bf47b2864d02d229241674127824e2b3c828820d183204d40ba420d826a4d720f9c5c10dca4a042d182fd159e070a0c9c6b5021e171a0b0c5b72911050e9ec82fc815b1114ac44077a1423b4a036cebd02ce3dda00fc21500ee01b400f40778b1e058403b80ad041a0b12056c1610b1e16fca4181ef043601dc47a8293052209fc05d827307fe050ca15953480db16fc13f82910b1e0584a4181ef043601b40568c3f0b7e09cca4185c300ee046c5cd80a1042e1e0446a847b1192180c5d740ad80ee0832036d1950b7e09fc139858f02c2520c0f7821b0bbe01b403b820d015a07cca4182210325007e2c781610b7e520c0f7821b0bbe01dc968918b004201c4162832f003e2e1c110c7032c59007e2df81ef0b1e0584968858d003e09a4139948304361d0408182208437177c03b828f19ba4b448c58b87004201c41d79382842b086c17f8215051e0d148c5421584360bfc1828077041a16fc3a081610b1a0854110827f267209ca110c3a5003e0c5c99e4215a32a08520a1c58f0b1a0884197814322da4cda10dc16120d616fc0f7858f00ee08342eb82c4842b177c0368291170a4b42106c5bf0032009c01092d110c60a44069827282c316fc2c685df0e0a30ba08dc3ff023630741ff84f107fe046c9968cbf0f3a01d4812816124ba1d04ac6942119f902ee14880ba8237046c1ff86011aad046e09e89710bf61dfc08d8c35025704f44b885b88237165c2ce858f1015038ea5791db20bd00ce19d92ba800b00145ad8033151a26bc088828f077e2bca019c9af14320444071811b03fe08343c4828f00662bcc9458b5f01e257bc6f88b590dea086a08dc00516b5038e0028b5b0222001400e968714322d1408d95f0800b579cb1b8a8d143200140958b04800b026c00287ff1ed5001610a8a1902224ae43dc809b0f1a06dc1a491cb11aa0a3c57980e3000a26bc0628a8c800b3dac4d781ff01ae03dc3d791ff246609344eb864f07820544294800487832ac45ea8379171505c6103856f0eaa05c2109c9731b3903960728213176a302402594da8777026cadd8f648753080c27292b2874b0a6c96894d319310e165538aa10a2e2a92194cfc71d62406c869803900ba1102180d03f2c3d0bce87c90211abe3af20dbc2f3052e19e431c8301036e1e2c0a782930ae2485c8d183a908d23bec8674301836e1e2c0a783bb0c7218cc0038571232e485c13683a903b2076c18090cf16620da41b7831585ee41a2180c14f036e04f4b35834d11f64b3c92b8e6f06010c0e0a792ce860352e415dd1a91ed50ad673f81a31d9d06de0db82f2846b451c15d8d1f223106de31c83bb056a0c0419a81b70aa200cc04c81b704e209b431c83cd052e58441818cc70322552411a4303852e2cc2180c67905e70ad45e942d780e6026a15ac01b053210ca14fc9552905094e2c48764817734cc05ac0bb298e505492e86cb0bbe1c44211829b04da09c496780b50bf902ee09e80ba803b00740788470847b0a3c1da41d18136261c7b241ab84b63baa0d3c62d0c9633820c6cb45135e020450c418b9d62434c20990ce830719e40c540df820201249d7405b84a605a402d8cec80cf060c02480df243a00b4731955f08620a6c18a80d300ce2b4c9dc4183805a557c278841901be4874016829b2736060c03484dd031a10ec21c870b0f0e243a0c6c02f1011060e01793db23d613c420c80df243a00b414d939b2aa6464cac5828c81bf00bc0c1804927b6037c56a8173041a150c68381b30735037e06f860309e1037e016818327b605cc06580770536012456a939b04d604f47318583000e10c418a89e70cae019c3ae865b2876346462183db15a64e7ca1f80df0e4a417a0c1c02d005e29cc731818c805f00b401993db005e060a0c6c02d01324f6c46191eb005a04f40d5859d0d9233bcaaf85ef1ca610ecac8939b25aa0a6c0c687892396141423281a7112106ae9ed91eb0c0617fc9338272834f08342a8418d8c060d24367850d065a15ac34a829e830749746b294c703161df436586ec82232d7450f818302222c340c68b1f02a20ce47068b6f034e0e040d541a78306287c5ae818d163e05440888b0d067238345b781a70357487459f41a78306287c5ae818d163e05440888b0d0672) (ReplayFast.packedGroup 6 0x5d605081c702c72324002415f852a0d2c1a481050056023c0af81c711920a5c002415f852a0d2c082802b0142193414b84f1011e00141808ebc82bb04445858ae7122a244430f4105805604141a5952b05fe046499c802b020a0d2c14b878923ca076417f8119042258dc047813d0a1a527c911921f0df61a4433f937108fa45b46ba8fa882930dbc37d4105820a05220acc62708fa053c2ee8b01264e24aa082c08f036e041414782d704e6401c8f54149abe2026a082c1050135023e14b808f036e0562047c28f011e509c14a81590dca0d241a581490142071c0c08004829305641a4918b011e1b943a0834b0fe2509c9ed82950bda04445068ae716162c3c0a492e50c8e13946c88d8907a90566a1393db0056052e174830705722832047c08f0dca06dca1387890b86458490e827307e60a3c1d781bd25ad023e2e1814b22c200ac3c491e503b20a5caf8878d052a04f4286949f0abe1a4492e937108fa27a4201824d0c4a0d74047414b8056509c183414995ce268c6b68b0a824f049c54d89f306762a5a093c12713f20cdc4fa4127867a0ce455740f59e4a4474225911281df07544018a68815f18b4298925480ab0974687402b80561b9416d404192aa171a015c6e500561e340208a1d0082049c01580af00aa1b8437291e503b21e34af88295027a1a8c0888bd915221af426d8b71000a4dc43b88b2d247205e41be8d9280ab010409386e100561b948f281db0f1a015405785c10bda181c12092030dea04445ec8b1d15ea2d8c35e83950c8e1b1c13b8b70808317b42e080550dca00ac3c686e123ca07d40ee804109da181c2ee81db240604f40888d7525663ba4044404180560a5400285ff01de1b8401586e523ca07740fa8055027a1b6c2f684e1022203d4020863f256503d627085ed125a03d404492b281df015401582950bda03bc0888a0b1ada25e2077c6e500561e34077875681eb19543fa40ef8dc200ac37291e503b607640fa80552be20a5409e80af0db617042f69203099e1334303847d082a0f94349822322da24b49b894091422052c07a824b0a2a03bc08840f5943205241a880f52171052e82e9067088641d20a4d03d01eb129c07a41278dc200ac37291e503b61e3414a813d0db6429409380050292053c26d892d0eae133c20a8a588293170430392030291049e37290a50dc200ac8f281db0f1a0a542e081270c0e480c002814994ba1352093c5ff0dca4294015878d2be20a5409e85ed0136001453a81d107763d9431f84ab1ade50cc096812f154d03d64ec80ef131a281c53e8e67148d03be21e8d90805703d42ff814f00561d744b3812700aa0a6c01580f50b8204f437085ff0eba11bc6968c1f28e6053c2a3839a8057015407a814f053600ac07786b50446049c0a540ef8dca015414d802d00563ab485280f5029e0ffc07780af231605249fd815925523d940b483d3202e421c16781f11f7d056602a829b01ea00ac0a7814b8b7200b4372841f02c629620a4c6e5029e04f436d86e10d6e136c111892d024e2962015c055053603d4a39814f027a02bc36d86e1191a1af435b84db044624b4093839b005647aa093d40504e503d6077813d00aa0a6c01680af0dc217046ab8607048249740c185dd01ea1c0c0939281159256640e481438c5a0442093c6e1048202bc02a829b027a03bc2e08d570c0e497407a87030bba060c01686db0dca3ab48528127028613f426485068287429493c8d4314c103d62ee802d0db61b8437285530db21af493c83e3281e3234828824881df1b842e080ef0c0e090438280f52be5049e37290a50812426207ac6e101de09042e086070bba015414d802d015e1b9407a826d04d60d8c17e8acf200e0fac9408f0881eb1704077860700aa0a6c01680f50f760da40668c9481eb170407786e10db6355c8e282410e0a015414d80af211a301407a818304e503d62e0802d276e38742a581c31aa903be09e8055053602bc36d86e10b8217fc0a79473247a0af42dc80ef0d2a42345f4822322da301435e8cc7125a09cc0c8854b280a58ea077c36b06da09ac0be81d90ba102be02a86db0dc21b942e09377015e17fc9c7869522da24b407780f5053633ac093937103c60f2c2b5412793aa2d840ac833081eb1b6c37286e101ea259419840f58db61b843728b6123ca07649b840ef8dc21b6c3729377015e01542ff938f0d2a45b449695cb0b821af415682f9029203bcaf891e52c6e07642898191225a03d2083ced71d1903d63ab913e81df015436d86e5015e4ddc2e0829b005a0f2c0ae40af8dca1b6c9bb80550dc2170427893210662076c05786e50b824c84303814b0dc2090466d87052be502be8f2815d0535015636d86e50b82041c0af80af09e24c84148814b06620a3c0f5828d04be097412d89571cca503c02a40af8286501413a80290bfe1704372810702be16e4696812701de050c36d80150aba02bc0ef8019009e2f7c07a415f821e0a1c84f40af820e050c37286db002a15742e08275005217fc09385b91a5a03bc0ef894101a2009ca0080af17be211420f40ef81de1fd20a1c1070286053c34a822304e5050e372814f0db60cb4143876104e5049e13a80290db61b8437285c108de24b41438bb0820f09d401485c1020e049c91e85b9021e0a0c920412780ce041c37282910dc2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4323864104ad00c61d18377059a1a0c355400f9faa003487e86110fc61e4c01f85bb000643ec330867921f205f42f885d519464082006c00321f606dc8478fd505be00ac87c87d72bbe1f843f187f70f26003478e800f1e4215fcab7800321f63f540068f1d001e00c40db908f05be00ac87c95df0fc21fdc79086092b5900c67ea81b7211e0b7c01590f92bbe1f9c41287130e720e2c0d190f6801f00342fc8fd5000643ec0db908f05be00ac87c95df0fce205c3f487c1069e0d4482e8e651eee000c87d81b7211e093487a8d2b0b0a0d0c87983091a390036001827121f5000e7ea860d00ca00c40068ebd2172003c0808063211e0b7c00190fd005643e4aef839f0fc21fdc12c923f013a43a4a9190f70e460e2c0ca9494800718342db871f00da1fdc12c8003013a46b43f3882507160654971406d8e3e20841c5819502e5018e0068ebd001e00c40398158801f01947ea85b71e3a17e49fc87f71c15003685c8fd500ca00e42db8083211e08ac3f087f7247e018c306821d0c8e0964051809d001e00243f38825100e45ec3c8803100da3c740278dd905be0914006905d0232036c05285810476408496e827d0a4247fc1cc90e4814b423c7ea82df007216dc11587e7104a1f848bd804f04321f6409990f9005643f4052812482672e642e990210a424392092c71f071606548af40db8232423c7ea82df00720c2484690fd014a1c7c161868114bd003616f825901460034004821d09f20a8c152830d0d16120c13e40a5a11e3f5416f80390b6e08ac3f3882510e243f438f838b032a0722041cfd5007200c430685b72172020c16482f505f646b482e90fd15961f82041c03100da3c7485c8073009e3f5401c80650c1a16dc04190fd005643e464b87e10fee45ec10e8275032640845ee8309211a4174216917521e5020e018806d1e3a42e4039804f1faa00e4306887905da1f84565917f20b901b67ea803900ca4fe43fb87e1192e43e401590fd10f242e2031cfd5007200c4032860d0b6e08ac62e87e10fee4fe412c8f1d013a018c14c811080c7415485c872321ed00c6032860d1faa16dc7bb804300623af4031908f05ca01b48d687e10fd21f9c3f287f70f821e8440b88a527f2096410e923f0012003406d80a5010622e409981f906b203dc3d787b123fe2134092862f0a6e115a092ca69061e0d0a031cf7700c643e40188ebd1faa325c3f487a100ca18343f087f704b2002460b90f480c70cd4032860d1faa16dc2f6802b21fa0bc444f87e10fce1f943fb8825114a087485c871f2a7e0e741c486470336358a018cfd51eee010c032860d0b6e00c419a90b905d646b43f087e90fce1f943fb87c1104a229412c821d001a09d403185ed00564b5487e810520421c7ca9f8139027609e41c481f71ac5018e0328fd5008616dc85c82eb235a1f843fb93f91e3a0124031806b0861018e7ea804302f900c67ea8f770086019430685b7211e0b948d687e10fee4fe412c923f1e3a0024006809d21d200c401590f921720404031819518e5018e7ea8f7700860b948d687e7104a1f848bd919b070e070c19d8b99204100c609e80491faa3ddc021908f05ca46b43f0880722f643f40ea82dd21e64174092803100d601a40318309060e071a032cfd50b6e0d3c0d38065037a06440ea90f3060e46f20eacfd521fa3ddc44f87e710e2423c1738c58839342e402790fd1faa0754a3590f72b0e43ca0c8c065037a064478e81c9026a43dc0eac1bb009e535a0e4cfd500ca43f40de908f05ce069c1a78e070d0242e438f8ca8837b069c0c88f1d1b1e3ddc03290fd034e0d3c0de90f3237a0d1ca0441bd9faa227c3f388710d5e42e2032c1a7069e3f542db802b1cca1a5487c8f770086019484782f71baa0b14160902100320084184822b0fc245ec5ee84311d7901967ea81a7069e39947bb802b21f21a540c88f1d05ca216c3f38817217201940ca8375037a0cfc18482c7023a048429941bd9eee3f5442d87e30f2601b40e18101037a37b2032c1a7069e39947bb802b21f23f5442d87e90f820b9419a81911e3a16dc0328137118e070c71890f280cb069c1a78e651eee00ac87c81911e3a3f542db81c9093e019487b41c9805643e47ea81a7069e39947bb82e503223c7442d87e7102e0cd487994091c620c241a181c38b0601b2032cf771faa216c3f1879305ca0eb403681010b0601940ded02107fe526a0d3d05d06a242e20c9d0fd005643e47ea91a3170243920c8c24d1245060e04f81a6830326a48458b3282fb439487c87a7082d05d651083811419057e0bb93451ae105765828a19067a2cda0acc04b1d5610c2082d61f060243f42588f7681670a3c059802b0a1902ce059829702ea13c4af882110f1a0414015808f02b205f418382e90c9a057c75e8ed3089a05720acc30705d205620bec297016608440ba802b020a023caf884f1060e13b4174864d1d7a3ac476a8e891da63a7c25c86b11d46475c6f482c282eb02cc1088605029e1e2401581052be21e34047949f0c5205f20afd45304d647aa059c295036e02cc139808f005604141a4834b02be18140ba80bf051e05f428a921d0ed902ce047802b02be181409e83f322da041414781b703ce0d2c1a483af02fa06f4059417d81560012059c005119244b40e395a5090202ca0aec15d1345) (ReplayFast.packedGroup 6 0x13600d8ffe8013006c1ff80f300120134466945f26b618c42db82e5229a1b94855404d811a006c1ff80f300ae017c02e804d001605148164009878a023400d83ff01e600246f288cd00ae01347ac82252552018480a8a27206901368d192d10849002e88e91a32065002631885b725523e5a000c08d00360ffc0798291009a044c0008f971d1216dc6f288cd1eb2017c8d18f828003044c04e808d009a00dc148801b07fe0a64079800906a6468c00581150fd21e84042800100ba05a4816400b811a0a4400491a3013a0a641a98113009a00dc1ff8ed100fe3a72004c113013a023402680370522006c1ff80091da639fc76185b729621f8c3c9844b08a63b1c76786b31d96002c76a802b1da2174c2fa400b811a006c76994b10fce21c42db829902220bc4252862d2995002600d83ff01e60024318822b119a33b43f0800b00ae017c8118167100e426488f8243063a0bc418482a720c5002600d83ff01e600ac08a87e90f420214004805f22363c9488e85ab0d52430208ac22b047e3692089c09d011a013400d8fff1de2112c2298feb1ff61acc7fb8f531d3220647fc40e182d23fe204ec04d0522000c046801b07fe597c04e84872346336421080d580565772026c08d0522527400d804d1186027446d80e11709027600d808d013a000c1ff80f32cbe475c6f286f0809b023400d83c500c209cc026824d25520f1409e806100a60a5404780d5161e23ec7dd820b0232348206ac3c5011e01840298295293a325436b8b31294a527464a86d7152a0a64088829115f2191c14a8b410ef2288410082ff2b4a0cd45b6827b106220a444291ff054209545b880d5219103e685381a12a5e27ba074c3c5243216d42d7802b22990296570856c81472b241bb835e813b48640158fdc81235794367802b277902060408170811f000c041814f0d2e07bc09e808f16724b7c04d408f8d2e1b42026c14f009901b62d5918718b90136036804d0056079a026d0d521a616ac3be80911d620ffc7e38039084a023c03f901b048e1df42f4804d0f3a0c945f79668811f433c8699083248640442bb8c630f3a406a036c09100da434c1ff842501223ac47e38039027a01fc80d957b026a09cc07290d080db43547e385b701223ac41ff85ed082a181404790cf2182017c03680f3119901b65a0811113720a6c248939b1afa2d52030c08300c2000c0a7809d255201b425a90d6813b4354954806c80c3020c00180611be63ffc86a80a50e2604f404e80e51e6d02766f9809d2552454204ec5b120261f8c3c9803f1c7a0ffc38c87152656075c2fb40618006020c9548df3027a1c4c05285ed01d201e407280a307fe014c07c86b300c21c7c8008f39047e1f8c3c9862d0bed018678a8fc721ae433424b868500c202746bd40f996ea1c7c78a844b218d039602992b1037616342a8854f02fe4edc07294c51d561d448f6967281d337cc954802f011a044a052cdf3014a03a495480db082a430438f911e81b7036c86940e9a29a105488e40a59be60294a13914c814b37cc05292a9005e02449ed80db8e3e453a052c3d700f2509c21240a3a19e1c7c8a2409d9bae0c8a041d4fd000501d676a8ecb0d0a0452036cd89088d01867588fc72106435c86686850ab101360348075084900ce2158250806316ac7ff402f9da653e4758400f8056241a006d5690bd62dfa003c04d0af9000e018800d21f6003c3eb90f9000640f47ea826b21723c74a5887e10fce45ec412806d04ea09fc017828f0222408403c80070cca175411c82370012002c02b806101063ddc5fb86a91f3e18b4019838c8107012c218406da1723f5404182df211e000c81e826b001a47ac803806d02320bd4702845b21f63f5478e94b10fc21e4400790f926ea3af442490e52af640842ea8bcd0f7d020e0368003207a09ac00691eb1186221c8799453069e401c87d8fd51e3a52c43f3882510e242e4041838b032a027417c809a813b003c3eb94b521f9020e0068031028643ea036c003207a09ac00691eb28a60d3c87d8fd5217200c400787d71eee2fdc0a1839c805f003c001802f2079018e2ea85f08063000c81e80631e4609ac01840079faa0b7c003908e80cb374c2f94063800640f4135800f0062098400680518f0a19ca018c00d23d500be13a827f05e5003e01590fd1faa003c84782e7000640f4136826b217200bc87d400f836e43ec007802b21fa000c81e8fd504d642e4017c5f90e3e297c34290f323d6221c461400f805643f4001903d1faa0bc433380e91eed0036001826d2079000e85c800321f606dc847824d1faa0b7c09e800d21fa16ec0078713005e43e4aef8ca9144e1f8c2c0868520ba1e4c2fa90f30f4e2fcc2b08d1d0bd20aba017c00f001a000c87d81b7211e3f5416f802f026a43da017c6790e2643f40db908f1faa1cdc0178ebd00721f3451887e70d021a1443890f30d5a03e4082400f800643ec00782711e39003e7ea800d21fa16ec00190fb036e423c16f86110fc21f9c3f187f710e21e4c0188f21247e15fc2c3860f001e43e435585f10ee21c8433688b1109e1152007cfd5001a43f430887e10fee00c47908609001e000c6b290fa8063003c088835120ba0d5c1a7800f1faa003487e86110fce205c43887e10fee027c2dd800321f606dc84782df1bb23b9c02883090682)) (q (ReplayFast.packedGroup 6 0x51cc00181110a2a17b402b95830d7e3ea202bc08907de2d2c57a8b51167a101446e8590809b00bc000800900f2006c14c80230b3649740158291293a0d4c2e188d312d2560c9de8c1d0ad60f1404183530572022c0ab402f801201e400d8299005a1454000802300560a4414a949d066a51cc9ae802f078a0d4c60e88d30106022c99a95831aea45147c8812305e225d41da402f8002002400d802d0a2a0a5419a947326ba06dc001840f1f5100b60008023281e002400d80230056000414c8003118604d435f92150109008e004801b05220a54000829901e6008c001802d005e3cd42279146805f1f5c001841102222ccc57787790186000c208935b1bca01644618627100100b601187d70006002400d8291000203cc016802f08222bbcb2f923726b6379402b86f10016477418f92dd168500be016802300364bea016c5150046000c004807900360a4414a949d192a000414c8627036e09b4193802f082231c4016402f8532044450a8b3315de08044b186210dae0f82016c00900f2006c14c811100461f5c0018295000203cc79a8ffd0cd642a482390d3071e22c416f809f0f56446c44294eb032a55e4231916b166223ec43390c92741008e00d8001004600b49678f35229a112c89386b3002644ea016c009000200bc0268c970fd21e842d880f3246e0a44967800b00ba450c60b802c809b4b3c7ff402f8046000400d802f1de2112c7f586b300263fda017c5ab005a002400d82990222189c0118291052a0004079802f16662bbc4b08bed119a379434b805909262a22017c413005d00e63598c54805f57543598013226d00b600083c5010600240798f53246e3e0cabc8f591f22104c6f240238012006c1e28001010603cc01181b7005a04d47998ffb1f2608fc91b87e922321e84abc902f00ba305c89f402d826a451a011c009003601e400083c5010606fc09a80f88037006c06780cd001201e40008291052a03f4081826b1f8e008c8d1802d079e000c94d809d0d365372016c01b001201e40008e1d201a000470e800305324974015801b04e23ffc7e3826b052a0324067802c8047006c1388fff1f8e09ac14a80c9019e002403c80010532008c70e802b24ba000c74a802d960e0f240c385ef1be2146a011c01b1f8e09ac14a80cf019a002403c80011262008c77d94dd01fe49140f1946280470004067829504e2006c7e3800900f224c47ff813d05220324066802d0046000c9e18efb06ce5372016c1030ed624744114023878a0f24583888f0a05006e004807900020a64079801b0046434c91b85b1218255e480d818b1bc9008e09a90d11c3a49745c7800301c6417c27d90cd1936433a00dc13d019e03340048001052a03f4081826b003616c401194dd1df6308c3828370804710441e7800280370a640888291019e000400d8a8914fe27bc32383a928e62a4200dc299022209c413582950522002401c8001003618fc323864101122bb4395837506fe2bac11381870fc249743fb821d208d006e13882950522006c576838306ea0dfc57c8aeb1c022b9a00dc299022231ac14a801b28e62cf200dc299022204d4138826b052a002401c80c9019e033400080f307060dd41bf859103f6089c4588d630fd21f543d0813d003623ec5988ac9123a236200dc01b01fe193c922805702be059c62d401b866a0d7c19994dd0b4e3de435e811a80130024000800326ce006c0048003000239fc09a8ecf0046004c7654023a59e1acc769844b1d8d006e004800300024bfa004c009020200b41e28001053217e4148907f003647ac2fe922b29d60c9c22c8c71081a4b4c03f95a0803700048be907f0522006c0178619117a008c01682992caa0a642c5865911ee31c2017c3c52cbe1bc43cb87e30f260f1401692fb1fc63ea200dc06923de0c7ca244009803600bc8f380771da6002474c80fd020609ac0158eb117c23a7c7688ecb05a63a8c0e78e8905d65094766402f84e2006e0048e99078a0a640798e7f23aa06dc1368ead1d3e3ac416f809f018e099430e82b480130f1400491d7001239fc76a8e990b7a0f1414c80f3036e09b43f68e9f1d62027c35487ab1d120ad419382651dce0fdc38b8eca801309c406680cf1d323b4c76a85bd008e3ac401782ed236a1f9c43884a11d96002425c946b1d1100261768047157646d2000c08d009a109c0468009009a3b4400084252af23a742ea8e991d6204f408180fd07fe006c33a892f07da070476a82ed0c25006e046800900023a6400d80cd23023ac40178074809b00040159405011a00247588e991daa0bb400d802f07fe000c66c875f1d12023c7654009800203240668009052203f4081813d009a19d4497813d0036000c074808d07fe03cc20f842710f60f5c33d83e907da02e45838de5263e002a026c01b0012000c0748291011a107c213887b07ae00ac0708fff1fee3fe47e3900105de01347a940e180360ffc0798de5001640ac80d90350e3e31b204ec0f31fee3eb47fe805d0cc6128c6048f52811f000406780cd28d502160798ffb071e4462026c001019e033407e810318110026148800101920334004804d1ea60f1400092a9011e04f409a80e51ff5013600080cd0192002402680e10532044400080cf0036282c25481350c8e0a54ab88a13287a28741c893031b220b842f688ef1419) (q (ReplayFast.packedGroup 6 0x575cb2f8db92552020c029900100d60ffc7e0804b11322294a9f860d1f5e375c80340619a3e570c7f291a31f59003600683ff00c24bfc001407588263fe2030c3ff0bda0f146f38d512535012e01780310cc2347cae18fe519463eb2006c5ed001a012c74c400d801a3fe2028c0b100a100360068f5300f200dc0b4802f006219840368fad194624cc7f2400d801617b41358faf0c1a0a5c0178293017e00c45bc82990cc200341e2936100c22d044dc8af90c5e3ae403d88a329f60d6a006c00b005e0a640018b072a460f22005c02f1ffe16c4017866122860034004829300ce00fc76984131d22102c00587e2801b00bc8a1807f1da6104c03a80030bda2de433085f70f0a1ba4006889504d6172495590750fee412486a8e69225101fe017914300ea000c2f68b7900f642ac0178b79027a1b5406f85790ead01ee2f6807a80eb17b40178b7900ea01ee19a8c9e80eb00ec2d8802f0cc242ac03d807f00ea44742c1840b1da501fe01790ab1ffe00c403d8ca300e901ee1ff841120fe3b4a03ac02f20661984a9095c280db104c0b48c5280d70cd401785ed16f24aa46a74069801252c43f187930cc217da008d1a32059003e33080670076000c035800900c201a40078ed1002252c43f487a10b6e00fc1db805f190e233401f808708a603048a3810d0d6644ea035c00929621f8c3c987e5114a1f843c885b7007e01b43178ed10022021c2bf860d00be0f7c6ef904680d30024a5887e30f2616dc03382930cc23a247ca840b2b863e0c8d18f58801f0bac007800929621f8c3c985b70526198403491a321a6570c80d406980ce198486090d308163ac201dc3c5005e00ec06a83c500ce0a4c0048bcd005e198403485bd005e198480984510fc64534137911c80d316f41eb901308a21f8c8a6800ba9f6002a01dc6a3005e2dfc1e2803a80cf0a646e9804b27b600ac017806700d2577417694ae80d3012c03393db000600ac0178fa90a8a12b4aee406780964f6c017965e8097143c025405d8b9a4b4c48640318b6200c2025c02f1f8500f64d49303136900ee149802f23d61bcc1fa813d28fe514c01782728013002479c8075007a00ec2068f30807700a43308ef12a5a00f2004cef100ba1a8c014802f1e6e198401e83c50bf23bc478a80090076182c30684b3124e3c9c78088871e6500ee8da80090fce161c3cc40298076019c79a8029007a3bc42de83c50bf208ac3f187931e623f8c9f580691e4900ee025803d1cfe3cc420780291de216f401d8d4500d3468c77f404b807a39fc798840f1de216f401d89591e4900a601e8ef100963b9479880291e4a100425791b1107e1fac2de83c50bf208aa025cf31007a00a479284011de2012c79c84ad00ba1512025cf31007a00a479284011de216f401d804b12b239fa025c27500523c94035803d078a012c034809700561072035cf311dfe00f42008ef1189e13143f984bf098220f479791b1269612b479c40299e6200f477885bd078a17e403d8f0b005239fc20795d91dca01ac25684a7092a3ce47998f2f0e3611b40158f35084e15dc9f08efe80d700f47988ef1189a39fa014c07b1e163cc4778803d00ce3cd420683211dca3f14025806b04ea00a401e84ad094e125479c8f331e5e4d2c6d884c701ce2484a35407b9e6200ec01e83c500f61b9479a840d00fe109c50a407f807a1b9479a840d078a17e477881170f3a01fc77f407b9e623ce40428e7f1e6200f4256807a810b00f42568ef10076103c15484771dfe483c782405b87fe4c943d3403b9e6200ec79c805b1e16021473f81691dca021473f81b71de200f41e28c9b118647ac38d8f2e810b00f43728f35081a0f14778907f1e2a023441c8ee5095e2afa02dc16d1cfe05ac772803b1e7200f41e285f91de2012c0158c1b1e6a3bfc206818f299e125416493e71e5d00ee01e83c5095a00ec785816b02da3b9473f8ef10bf20b9c60d8eff031e016c2a2403b807a12b403d8e7f1cb620fc3f58ef1007a00ec0db8f37236a3c5203dc03d20fe3c541ff8ae31de101761768f1480b70ffc2788f34807b3c7479880891dca00f479c8ef10b76227c3f1879300b605ac0b48f0b1cfe4f6c02e8f35105e3c9202dc05b1e6e0224772803d1e723bc444f87e90f821f4479884b10272042c7828137032a1f9c43888730fde3cbc35687130e3a3ccc24684bf09d6158c2a8405b81123b94798803d1e723bc444f87ef1e5e1fa43e087d1096204e40858f050d3e04243f38817036e3c2c1a18309060e0b0a01ec02b007a566478e403d829e0ffc79b8ef11e6a16c478e80891dca00f47988cb71e2a0bac11487e90f42506c73f808502d24f1403d819b032e016a044cf1d25523ce478a80891e160b8c0308f1d01060ffc0298ef119521604309822f1e6902260308f1d0106053c79b85b31e2a3cc477882ed04521f9c43887f91e5e3a8417a8f050d0e2824a138f34810b39fc03a822d0f3e305a03ac02b1e69017665a943880b303149ab405781ae067c1858805061e22a202ad2cf0f4d01362308ec3080e3b42017c633036e04f45ca402d86660ca2011c6e3036e04f43a3810f07ba127413f840280372b945854017804e005c02a40098e3e0582000c02f005a1454011800900360a4414a8001009a000ca398057081e35d49ae95cb2501015e01582992446) (ReplayFast.packedGroup 6 0x87a085c001117d042609e8bf8820b000423e4103800230ea080c13d0cbd03fe000858881fb000447e40f9800229b207ac13d11c503ce00089a481d3000482240e780024252072c13d2479038e000898681c304f48b640df827a2a6206dc13d12d1035609e911681a70004a1540cf827a2522066c00125c9032e0008982819300046f440c780020a6a061c0011319030600089c6817f00044e040b980022742058c001138502b600089c8814f00044e6409f800225f204ec0011341026600089a2812f00044c7408f800226a2046c001134d0226000897e810f00044c84085800226ea041c0011379020600089ac80ff00044c2407d8002276a03dc001133101e600089ae80ef00044ee4075800227b2039c00113c901b600089c480d700044e74069800226d2033c00112f10196000897a80c700044c940618002262a02fc0011371017600089d280b700044cb40558002267a029c00112ed01460008994809f00044ce404d800226fa025c0011301012600089de808f00044f140438002266a01fc001139500f600089b2807700044c440398002278200fd3210056007a01bc001013100d6098837a806300d40158030806b34dc018c02f014e300a014c09b0575003600081b7005e0444006829b0f1a00d401489a10c8e00c2014c1b7006a1e340178029006e2bd450e80d7005e04440db862706c21edcaf488b116e21dc49e64037805e06dc0888777040e00dc32383292be2282c53f819d010100de01781110c4e0ee493b4035836e1e340a7802f0222189c57789ab1696191c09a9642806300bc0888627136a1ddc33688b1110a15bc4bc400d805e00040a7826d005204443138275051e3bac1948031006a00344d489ad136a191410488e724ee22cc0d189b109be263c5e694fd0ab659c2006ceeb04ea00bc01481b702220034af4803700722cd45a88ead0826237a006c00d1ffa411c7689031013e01f474d4039806e2cd45aa838306ee2a2c5938649162d00de01781110c4e191401b8b41167a1dc410392771ad20f5c0264037805e04440a786270ef235a41eb8054806b053c01781110c4e2ccc5a18b4b026a239a018c27506523bac0a7802f036e0444313803116662d0c4d582050c8a22ccaf492810c4219241b24031829e06dc18187a719ea093a00dcba9060d004e0a886c502521a2c18c4011991a490c631400fa12a00f2005c135001600bc0088297005619dc33e89070026003c19a940504e600d490b8031003500d6005802b0022241c14c8009224200bc13980130016003c33e8677002200c643080308027002c0158011120e0a4c14b8035027a004c05f8037060e00e401d947f166100ee005802b0022004c01c817300063da45388eb1081e433a01cc00b005600440178035052e0a4c4838013017e00dc1838677026a032c01c90d120be17bc31b4039801600ac0088035052e0a4c4838013017e00dc183813d020a51fc01a82971f6900de14c8ae715fe2c3c4d180d70eea11146284035801600ac69b4031827a0fcc4a6400f801e002c9ed814b002300440059427002700bc001803b2cbd004600582990022000c018817f002631f2018c02f053204d40bf9148802702c4027802f0532034c03980ac8023509c005400f8056002a006c03f006a3a62005c00b005e4534006827300a2021a006c02f001645347fe826b001a0ffc007400d805e0a4c005914d1ffa16dc135803b001200fc115800d224e514c1a787e7104a000c86980831f2a0bac0ce838b2b32036a006c02f001610a45e3400b852600dc004800b08a619840178031001a00ec809844b0fc61e4c001806700223b1c76786b31d96004c1ff85f6802300dc004800d005e00c480987e30f2619842058043082600e4031801080730ffc01b80090016114c006803b005e17b401890130fc61e4c00180670cc203d401c82348087003401b8069001500de021802f0096003400580310cc200dc024817300ba3d6c3068f6b00a63e6402391810005011e2f6802f008600dc006817300ba002c0258f5b0c1a00c414c8661078a011c3cb805b15ba31743f185370f263e4c8d995c3036606e42e68b8d1eb101760da81af0a8500de021805d0bda00bc006800b00620a64330803700be1e5c3f18443089a1e4cae185f30b9a01948139523205d00de006802f0062198401b8e890456102c3f18f830f26328cae18f5880bf000c01792a916fd017602e956b0005017600585ed005e0a641e28443178a1044622952300ed010e2f6800b005e017403080030886010c0288bc48087002c03080030cc217b4006805d089a00bc018804304561f8c3c982991f8a17cc25785cd00be01968d191ef062e08d2030c02f00620034021822b0fc61e4c330956b0bed01760178031001a010c11587e30f260a6433080610daa01740324061805e17b4018800d008608ac3f1879305321984001805b1f8a17cc25785cd25a6017e01780310cc2570c816405b8092016a029d53f05da10bc453404b84d6012c00580690019012e0068009005e17b401890130fc61e4c03386610096328c029841300c63a72029c0632059012e026945c801b00340338e9900ea0034004804b1ea600bc0338e99006a0a4c018866100c222743d080531f5a01b47fc4053a3463f9402f8c171ff1012e7e3802f001a0a4c004800b0cc2)))) (q (q (ReplayFast.packedGroup 6 0x18c5548a9f01f20b52056c03309ae02c435a86bb0022071406d86bd0a7e1d8c0968375024e043405680d5017d049e35d86b5019e1d8c35e8bb91722035696483c701aa1ff430d410d80b2149c3d78bc917a2214457892c8816314fc06d86bb0d6a004406786bd01e2293c5d38ba11536149c058404b949a012c2938a5281b7036c020c6b50d76010400840f9866a02440934041838a010206dc03301e2036c90e857481b748741bc801101663dcc35a86bd0ec600cc3ab8be701b640ecabb8ed881b728442708b2c80ef0ec426984e11485004639780330d7a03c43be850510aa1b34008878d013601dc8528f65023e04c406940778e5e2154008878d0efa141436687570d7a03c4008809b0efa1cbc42a82970f1a1aec28286cb18c61ad411e82e1059601da069c50909a6138450040778b523d7a008c6bb0e5e1df435e80db00ee1cbc3be85050d9a16e442a80330d7a03c455180d3157a134c00890a481a71af4397877d0a0a1b3403b80f1154601ec35d85b910aa00cc29f9505002242947b18f65026e135c8b0849913e60314786407b8d7a03c404d40778d761cbc3be85050d9a215463180330d7a03c403b837306fe036c55c8aad066e429426b813c80ef1cbc3be85050d9a1b2c42a8c6300661ad435d86bd01e2036c2d48ac701360b4452782cb024e3d7c1bc84d7147d00ce03d86bd028601dc35d877d10aa318c01980f101a628f484140d381b6050203dc1430efa01dc42a8c63000a1af40788b1905a101de35e80c902861df403b85150e7d01de00286b50d76043c0e2811115e604ac03d807716b60efc086407780f604ac00286b50d76043c0e2811115e6033c0698077180207e406b80f901ee30f43d7817902f621445f18c07254614fc61340f9800a034c03b80c500f5034e09586bd01e203e404d80d281f301ec09586b50d76071408892bf216e20c203dc12b000a1ad435d81c50222033c078807b158a2b4407c82050ef20eacafb883110b2112c951412b8d6a1aec0e28111019e00cc00280f1025601ec5628ad105aa0cf44ff412b800a1ad435d810f038a044457986bd019e032401980f106fe25445f8895300ee30040a2812b16b5051603b88d5028e301a019c143000a1ad435d86bd01e21df455080c1174600cc1ba8b9301b6033c0e280c9176e044439f8515028a23545e08147922e016206dcc630a0a2ad413180da828b2f0c49c89370182043c0e28af3022204ae0aa916a8067001435e8ba301e22a840198fa31785041635a86bb038a04ac48040338d7a00ccaca8bc08067001435e8ba3018203c455086b50d7613bc0a281c50256041451c8033176d051635e80f1154205ec0028ba30182044495f88310faa312c0d441438d7a1cbc0a181452a3a2f0a0a2c0050d7a050c5d180f115421c145c983750e062f04060851d1d0d050e0a18005852e00120a1c0f10e0a1af40a181410063026c01841438136057a0a0c37306fe2ada09ec37306fe27da099cc15013901660fc8058824b053c0f34121829e352a08ec00b018d00be0179406804f009c3da4105805e5512080c02f18e103d6006926c8157235c05540ef872e0c4418980ee81a7038c7b5404988ea0122045c02f0115032600680c9004200bc0db84e7188e4ef2064c021015306dc37740218042009e90e800c80430084261800c804300ac13681b72486009c010814f006e0dac7e7852517ca062a013c02f036e003477382332bc9008605480210586165c5f4802f036e04143774021805e06dc010858b0b1a16fc0a24021801a048401380a9038e00bc01095db028e501a010c019029e544c08e8037004202a40e380d3265a03245e640d3836e003490e814f01520064a898a3b09350326ac693e8815300340db8090811706dc05a400d805e06dc006808b029e57fc377408b801a06dc31a863b0efa04ca006c14f259e1714017802b036e40440a780f5280e18f4638827104da58bc054800d011635d422c408b8202022c0a0855a801b540406490a327c20032064c7f50ce20fc40898bea815300bc01581b7202203d4138815a814323440e693928083043c063403181523daa014c39701ae072a007d2b92ab64bfc0698781001e00c409e872f0dca0fec6e2802880634ae4aad92ff0192457c29f878106ce520c23d86e70062050c464811501423ac46168ba2801f4ae4aad92ff0192457c069853f0f0200c4007836718be122c02086ed0dde050c4648b890d9e2c640d84041a5721e340ac400f8e5e4ae4aad92ff01a61e040128125001e0fe4996400f8d6a1aec007804116262e246e241258f0200a695c921d232e00a40ec8d01151d008e01880c7050a06dc99f94b302e6032416c86bd024a1b945f788550b2a17a4381802323b6055a08bd4b3022d04f635e813d02c203c40648695058609ac6639077233d0586382826b06d5057e5278bf11ed50566547802882af1fd45e681530a6904f607880c91bc2049437281732826109c5e681531601003e09e829e8003000400740238002008a0a5c0010301051609e9654808304f402041438002058a09dc0010c99001600080048273000412941378002074205ac001016904ce09e855e82530004a9b412580022e6a091c13d173d046e000841a812b000404a4117827a127208ac001031902de00080b6822704f4a66410d8002) (ReplayFast.packedGroup 6 0x16ac91988a90c1a175454095f12b560cd450681290032004c57d401b81322c2c00d83bf0015006e5738007051e2bfc58581fd001614bc9178889106639d458740198bea244448a937a8013191c06b839701de015a001c14f000e0034af380c9036e003400d802b04da000c5d594a705fa0e9c80892432bca1e1c0ec814880070064138801b0b8a09b401792cf0056002428a8003019206dc006878d0c4e2f345a783a703b2007415c82f906d2146c9af401d801602dc52589fb0d31006e13681b7293e03240db82ff060e046400680a90b7e488c1d38787012200940ec8adb0df50066a8e800c8017002c0884017801612a2008c00b1215003e00580fc800f001c0078011086e040c05a8e03016602ec0634011801e001c0db81ef00220484a5d4011802206dc007834b20f6001c6f887410dfe1c04084810b290641a400f877d066a0d1c781801704d607b470240178a2a3bac14681e503ba01148cb932d26b9004600780070022007400d4011801e001c0db83471be2380437f850b20d20484a8d400f800e003c0a781250bb5003e0078007003a1df407a400f800e022c3a08df10e02003c01b86ff0e0a520c00e809b293e41a408480b3281e031c1a6801f2a4e005c05585ef022a0aca003c02b0022008c00c80070046004435e80212bea3dcc9fd87f100f600cc078877d0dba52cc39f8cdd01be009c08f80fb16122c2c540851d1f41009e69f80d3006a01da003c0230022001c38180268033490c01340078d6a00b49878019091e1aec0a6801100461fc403d800700661af407880310276041c73c83848063008c00886bd004257d47b993fb00f6054a016c02300221af401095f51ee64fec03d8153004600443f8807b000e00cc35e813b195a024a011c0112ada003400380110d761af4078877d0e7e1c14921803104ea00b40f488f9087e008a018c105018d001e35e80c9002252cc35e80c900221ad435d877d005600c436a8007022d00c607886bd005600c404d8855006e1af406480110066037c4f588bb187100c635d86b50d7a2cac00886bd01924cfa008c0110d7a03c4018401180721aec35a8011038a043c90e80c6807300fc01d8063002200e402086b50d76071406780f1027200cc09785150d462a445458111023605bc3bb84430979010601f83790022010401c803b01e204e40318515009a010c01c801100c600fc01d804106f20134019812f0d6a1aec0e280cf009e014458e80490516012c5964051867203b2027c0d7072e03c409c80110c7e1f143e491ff22de095445480f7049a08c40cc804b0092074c0a88bd6809b03c409c86b50d76043c57a8033025e1ad435d81c5021e033c28a856911021f1c3838ae900920a2c02580b116f901261a483b30ad5010e06b8569110645bc0629644807300ec01f80630d6a1aec00881c5021e033c31f851500661af407886a3008600e402d804f008f0cf41c84039827204bc1bf804700e60254041807d0eee15a48ce80dd110221f402e885710d221441eb84bb08ba11cc21492ef09a2012401c40438d6a1aec00880cf010200ec0788139007e018c35e86b50d7600440e2810f0c7e1454026808d07260de402a8087009e014c2b480dd0eee0d54444885720ca099c1eb804300a20d24a4c404d807603c409c80630d6a1aec00881c5021e1454026804a80a704e40438213009d0136126805300ea084c0264053849a014c6ce809c80a7200c44292a100d1012e35a86bd065649141a49090807700fc03186b50d7600440e2810f019e18fc28a80330d7a03c4351804b01c6014c032807f01860de406e80890076018407f85690eee49dc43e84bd10a2110c22e403b80fe1af407880e3013614fc68687df0075012e01f86b50d760044067803300b214fc035837f02624874025406b8d6a1aec08780cf0a2a00cc35e80f113e227f450192a71e5610ac4fb885329ee0f1c43b824d065649140bb84f308ea467c500405980c61ad435d8011038a043c067863f0a2a03c402c8a05140e27c44fe82070eee474c6a48d6d01ae01b202cc03f00c61ad435d8011038a043c067837900b2299447888f3144a29040f08a6680b307e435a86bb00220714031851500d629e42b4888322de0162035c6b50d7600440878a0b0a2a0044031863f143a03640fc80a6807f018c35a86bb0022071408780cf0c7e145435e80f1007e27cc04f8a37144628b40fc80d700d628d4053c7771ade474c6a4806da4ee215c2d58d0480d7027c29f8a3300b2493c795403f8d7a03c454080630d7a03c404d86b50d7600440e2810f019e18fc39c851500661a8c09681f7015a01ac036808501ba00fc05385690eee21f425e8851078a510422e403f80da14fc3d6803f08563e12056c1f7006604b435a86bb0022043c06785150d7a035429f80ad01ae036c5dd817b018a1f4c0d240db8d7a1aec35a8011019e043c019812d0a7e02b40e280db0e5e145429380590f5e1ec48ff91f724660694126817702f20dbc5cb40db977a149c5e840d58d6a1aec00881c502221af40198515161604b4058c777018a0282031c0330d7a036c03180b109c22c2a058c0db0d7a2832031c0db0d6a1aec00881c5019e1af4078853f00c627cc04f8a37145a051c5194063a43a018a056cb7b0a4e2dda031c0db0d6a1aec00881c5019e1af407880b1015a)) (q (ReplayFast.packedGroup 5 0xa7445988e102a21d2c4074027802e000c100800700160b2409a802700222dc41f38698804f011c0014023851e008200bc027002d006e147928b0041005e00b8a15000600a450e806711da23a4005800714424bc44f7801b2766528c441851102ea22340f080211c3219240f685d9142d005e0158003000e05d42888029143a002c51092f113de432c0c2937101c2008c00b813525ea029419a811d0d4637ac974402b800e00ac00140298052009e14780268053001c001802b0a2205d4510800b00ce337c014402b80ce0814510800b002e04d434c402993de004c08e4027800e002c90e8a1d004600843238b9d14410096297812d0141008e103820300cd006e26f801a80430474010921d15e9008608e8af3141602740058777004229fc297812d02660282010caf30042001c57c402194160ef444087c7141654acad580050e0e2ba200fc0032742028c8d08ac8803b39d441888270faa0e0c29d86f70af611fc25284f48037032c2b18d75000e2984298800307223a1c19a815d1c9e0ddc9838b288007002c0038b410c5a000c0478a1303fe002c09a801b167a001c5a0862d24aa02942d68b9d0c86190448d891f07fe513c3528b368037002c0038b41011e006c591813f0039000e0a580370005006e08e8e19000e2d0400d87131426002c59e8b371676145c270800d0c5a151c8ac401b80360076af38a868007000c769401b9676002c04780071682284c0ff87710dee2cdc0bd845f000a007408e83a704b607641b783690036039418a401d94262ccc0a5803709c63b3200cc1670141004e107818511824e44324825b05621d740098c41051a01c49098123020209ca009c0eb024630ca002c01315fe487400240138032002c3bc809900260e8400388fb2a1100661d08007002623ec41880990026001400380191556312c85b4019800a1e1c04c800b040a18b434c85150ae1004eaf380058026030400c811d0026001200cc019000e0afa00cc00b16164abc4448833051e2bfc4708e87000e004c0068019003e3d0a00dd2430056527a00cc8eb0027006c00e8aff0032004c585800d000e008404280b907224c0c1bb801f017d00860098ae700322c2c005801d15fe0824917888910662384743801b000e00345f2801f866a4ba412d8c8d0eb60adc00a812304e5006e00d8a80803b0a3c0098ae6803314ac5854013961614ac13a801302390026917887d23fe222432392611b221ddc6a491d3246622a40c1835506ae00a400481650686204c5ee40138016191c00d8b0b000e004c05c809f04062e72009c00b0c8e0e5c5858777040e4abc8e9888110fa35bc930881123fe) (q (ReplayFast.packedGroup 4 0x2608e801700060804003800b11f62cc412d800900220e0c541862d0676054445994a909961d2c4168a8b10220c6c0d54011800e23ec598811d04b6002470c80050006002c56482d503da2d52007c135216d0016003805f002e000c100800b00f2047400292bd1056222c00780bd0119003e02f8e19001e4c2c01e4005800e000c0008011023a017c1c0800501cd004608e80170006001c02f8097040201e40d6801d02f20042002c0130009004601e8e190119002615588d903c60da2000c011004e00140068017000608040058779000e04d4917887d23fe00a419d930300022cc40748009198e04742a68275002a006454a8a830c5a2e7405282ab0c82233c83e4019818a006440f4015826a0034005904d0c5a2a545af80c500490026126825b24660082000c017000608040088195026a001c0149303004e002c00080090042001419a833b0056007c367801501a20034016827f04ba15ac089959a805b1b3c00a80d104e500ae09a800b21960614324825b25d2230459081890dea1d4431680af0ada17b4351806e8003005c0018007040200440148135004e001400080f30c920472014c00b026a48bc44488332952000a008c027000a005c0018201000e002c0088b7100d204d466f811d0d322a447f681850c92096c1b493a1163a) (ReplayFast.packedGroup 2 0x28007002e000c06680010036002a002c00b000e005c00180cd001a0004034828f0009001e0038001000600345b881350016017c01192af10fa47fc6a4859f24650016360802080074874000c0012bce001400b80030402001c0058009257a20c4008800f1529004600180170402002400581350d41)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34540 : (runProg 6 (evenMask 217) (s34540,get4 s34540 0) p34540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z4915 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1820,(R Z5725 u106 106),Z1820,Z1820⟩,⟨(R u124 Z2684 124),Z6580,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z159,Z3760,(R Z7635 u94 94),Z159⟩,⟨(R u88 Z1158 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),Z4138,Z7755,(R u88 Z391 88)⟩,⟨(R Z1337 u94 94),(R (R Z5225 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2329,Z6158,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4740 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,Z5463,Z1513,Z1513⟩,⟨(R u49 Z2515 49),Z6414,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z7136,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3598,(R (R Z7355 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1867 u104 104),Z5775,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2743 113),Z6626,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3809,Z7665,(R u1 Z201 1)⟩,⟨Z1248,(R Z5108 u106 106),Z1248,Z1248⟩,⟨Z2144,Z6050,Z2144,Z2144⟩,⟨Z2961,Z6810,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4216 u20 20) u84 84),(R Z7789 u108 108),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z5246 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2354,(R Z6200 u82 82),Z2354,Z2354⟩,⟨Z3196,Z6997,Z3196,Z3196⟩⟩,⟨⟨Z690,(R (R Z4769 u20 20) u84 84),Z690,Z690⟩,⟨Z1606,Z5534,Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7163 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7452,(R u1 Z42 1)⟩,⟨Z962,(R Z4994 u76 76),Z962,Z962⟩,⟨(R u38 Z1929 38),Z5853,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2808 63),(R (R Z6647 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3861,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u38 Z251 38)⟩,⟨Z1283,Z5137,Z1283,Z1283⟩,⟨Z2191,Z6080,Z2191,Z2191⟩,⟨Z3009,Z6846,Z3009,Z3009⟩⟩,⟨⟨Z502,Z4410,(R (R (R Z7824 u40 40) u104 104) u108 108),Z502⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5267 u20 20) u84 84),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2378,(R Z6230 u82 82),Z2378,Z2378⟩,⟨(R Z3228 u94 94),(R Z7028 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),Z4814,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6510 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,Z7596,(R u1 Z100 1)⟩,⟨(R u86 Z1057 86),(R Z5020 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,Z5978,Z2015,Z2015⟩,⟨Z2859,(R Z6676 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z4018,(R Z7732 u94 94),(R u79 Z331 79)⟩,⟨Z1300,Z5183,Z1300,Z1300⟩,⟨Z2255,Z6120,Z2255,Z2255⟩,⟨(R u124 Z3108 124),(R Z6884 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4568,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5298 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6292,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7107 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4854,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z5653,Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6546,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R Z7256 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R (R Z7285 u82 82) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4920 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1827,(R Z5734 u106 106),Z1827,Z1827⟩,⟨Z2700,Z6590,Z2700,Z2700⟩⟩,⟨⟨(R Z166 u20 20),Z3764,(R Z7642 u94 94),(R Z166 u20 20)⟩,⟨(R u88 Z1165 88),(R (R Z5063 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),Z6018,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z4174,(R Z7761 u108 108),Z406⟩,⟨Z1341,(R (R Z5230 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2341,(R Z6172 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6974,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4746 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),Z5511,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2524 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7147 u108 108),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7376,(R u65 Z29 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4968 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1871,(R Z5819 u106 106),Z1871,Z1871⟩,⟨Z2755,(R (R Z6632 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z218,Z3823,(R (R Z7670 u40 40) u104 104),Z218⟩,⟨Z1260,Z5112,Z1260,Z1260⟩,⟨Z2148,(R Z6059 u94 94),Z2148,Z2148⟩,⟨(R Z2986 u60 60),Z6819,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z465,(R (R Z4230 u20 20) u84 84),(R (R Z7801 u40 40) u104 104),Z465⟩,⟨Z1387,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1387,Z1387⟩,⟨Z2358,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2358,Z2358⟩,⟨Z3200,(R Z7011 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z695,(R (R Z4773 u20 20) u84 84),Z695,Z695⟩,⟨Z1629,Z5538,Z1629,Z1629⟩,⟨Z2541,Z6472,Z2541,Z2541⟩,⟨Z3373,Z7169,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7472 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5001 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1933 38),Z5883,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2820 63),(R (R Z6652 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3875,(R (R Z7707 u94 94) u108 108),(R u86 Z276 86)⟩,⟨Z1288,Z5144,Z1288,Z1288⟩,⟨(R Z2236 u108 108),Z6090,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6861,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4470,(R (R Z7828 u40 40) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1427 124),(R (R Z5272 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6252 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z7034,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4820,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1736,Z5572,Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R Z6518 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,(R (R Z7242 u82 82) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,Z7609,(R u65 Z117 65)⟩,⟨Z1075,(R (R Z5036 u76 76) u106 106),Z1075,Z1075⟩,⟨(R Z2024 u104 104),(R Z5986 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6686 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7741 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1304,(R (R Z5209 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2264,Z6132,Z2264,Z2264⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6904 u82 82),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z580,(R Z4658 u106 106),Z580,Z580⟩,⟨(R Z1494 u94 94),(R (R Z5303 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2476 u40 40),Z6316,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7118 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4885 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1798,Z5660,Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z6554,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7263 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7290 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1834,Z5739,Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3773,Z7646,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5069 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2135,Z6026,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4197 u20 20) u84 84),Z7766,(R u1 Z426 1)⟩,⟨Z1350,(R (R Z5235 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2345,(R Z6186 u82 82),Z2345,Z2345⟩,⟨Z3175,Z6980,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5524,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6438,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7380 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z917,(R Z4973 u76 76),Z917,Z917⟩,⟨Z1897,(R Z5839 u106 106),Z1897,Z1897⟩,⟨Z2781,(R (R Z6638 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7678 u108 108),(R u65 Z227 65)⟩,⟨Z1267,(R Z5120 u106 106),Z1267,Z1267⟩,⟨Z2152,Z6066,Z2152,Z2152⟩,⟨Z2990,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z478,(R (R Z4250 u20 20) u84 84),(R Z7809 u108 108),Z478⟩,⟨Z1392,(R (R Z5257 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u38 Z2362 38),(R Z6212 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3211,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z704,(R (R Z4778 u20 20) u84 84),Z704,Z704⟩,⟨(R u88 Z1650 88),Z5545,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2545 49),Z6490,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R Z7215 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R (R Z7571 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1043,(R Z5006 u76 76),Z1043,Z1043⟩,⟨(R u38 Z1943 38),Z5954,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2840 127),Z6659,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3885,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u86 Z290 86)⟩,⟨Z1292,(R Z5165 u106 106),Z1292,Z1292⟩,⟨Z2241,Z6098,Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R (R Z6866 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4525 u106 106),(R (R Z7832 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z5288 u20 20) u84 84),Z1452,Z1452⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6266 u40 40) u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7045 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4825,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1761 u102 102),Z5578,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2596 49),(R Z6532 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7248 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R (R Z7614 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5041 u76 76) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2029,Z5994,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6702,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,(R Z4089 u76 76),Z7746,Z349⟩,⟨Z1308,(R (R Z5214 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2316,(R (R Z6142 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z587,Z4710,Z587,Z587⟩,⟨Z1499,(R (R Z5309 u20 20) u84 84),Z1499,Z1499⟩,⟨(R (R Z2501 u104 104) u108 108),Z6334,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R Z7125 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4906 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5692 u106 106),Z1809,Z1809⟩,⟨(R (R Z2669 u20 20) u60 60),Z6564,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3501,(R Z7268 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R (R Z7336 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1854,(R Z5768 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2732 113),(R Z6612 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3795,(R (R Z7653 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5103,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2140,(R Z6034 u82 82),Z2140,Z2140⟩,⟨(R u113 Z2953 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4206 u20 20) u84 84),(R (R Z7778 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1364,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1364,Z1364⟩,⟨(R u38 Z2350 38),(R (R Z6192 u82 82) u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3190,Z6992,Z3190,Z3190⟩⟩,⟨⟨Z679,(R Z4761 u106 106),Z679,Z679⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5528,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6450 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R (R Z7157 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7434 u94 94),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4978 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5844 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2794 86),(R (R Z6643 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z238 65)⟩,⟨Z1274,Z5132,Z1274,Z1274⟩,⟨Z2156,(R (R Z6074 u40 40) u104 104),Z2156,Z2156⟩,⟨Z2998,Z6839,Z2998,Z2998⟩⟩,⟨⟨Z483,(R Z4395 u106 106),(R (R Z7819 u40 40) u104 104),Z483⟩,⟨Z1397,(R (R Z5262 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u38 Z2366 38),(R Z6220 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3220,(R (R Z7021 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z712,(R (R Z4783 u20 20) u84 84),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5560,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6500 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R (R Z7222 u82 82) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7584 u94 94),(R u1 Z89 1)⟩,⟨(R Z1048 u22 22),(R Z5011 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5962 u82 82),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2849 127),Z6666,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3996,(R (R Z7723 u94 94) u108 108),(R u15 Z309 15)⟩,⟨Z1296,(R Z5175 u106 106),Z1296,Z1296⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨(R u127 Z3063 127),Z6870,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R Z7844 u108 108),(R u79 Z550 79)⟩,⟨Z1464,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4844,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z5598,Z1770,Z1770⟩,⟨(R u113 Z2621 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R (R Z7252 u82 82) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7623 u108 108),Z141⟩,⟨Z1142,(R Z5051 u76 76),Z1142,Z1142⟩,⟨Z2105,(R (R Z6002 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u88 Z2898 88),(R Z6720 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4100 u76 76),(R (R Z7751 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1324,(R (R Z5221 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2321,Z6148,Z2321,Z2321⟩,⟨(R u63 Z3128 63),(R Z6914 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R Z5424 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6404,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7131,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R Z5710 u106 106),Z1814,Z1814⟩,⟨(R (R Z2673 u20 20) u60 60),Z6572,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3519,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z7279 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z4916 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,Z5726,Z1821,Z1821⟩,⟨(R u124 Z2687 124),(R Z6582 u108 108),(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R Z162 u20 20),Z3761,(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z162 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5060 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z6010 u108 108),Z2122,Z2122⟩,⟨(R u49 Z2914 49),Z6729,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4142,Z7758,(R u88 Z393 88)⟩,⟨(R Z1338 u82 82),(R (R Z5227 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R Z6960 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4741 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5489 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2516 49),Z6416,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3294 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3601,(R (R Z7363 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4952 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1868 u108 108),Z5785,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3811,Z7666,(R u1 Z206 1)⟩,⟨Z1256,Z5109,Z1256,Z1256⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨Z2965,(R (R Z6811 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4222 u20 20) u84 84),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u65 Z450 65)⟩,⟨Z1375,(R (R Z5247 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2355,(R Z6202 u82 82),Z2355,Z2355⟩,⟨Z3197,Z6999,Z3197,Z3197⟩⟩,⟨⟨Z691,(R (R Z4770 u20 20) u84 84),Z691,Z691⟩,⟨Z1619,(R Z5535 u106 106),Z1619,Z1619⟩,⟨(R u113 Z2537 113),(R (R Z6467 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3366,(R Z7165 u108 108),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R Z4996 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1930 38),Z5857,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2811 63),(R (R Z6648 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3866,(R (R Z7700 u94 94) u108 108),(R u38 Z256 38)⟩,⟨Z1285,Z5138,Z1285,Z1285⟩,⟨Z2212,(R Z6082 u108 108),Z2212,Z2212⟩,⟨(R Z3016 u106 106),(R (R Z6849 u40 40) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4422,(R (R (R Z7825 u40 40) u104 104) u108 108),(R Z506 u76 76)⟩,⟨(R (R Z1418 u20 20) u60 60),(R (R Z5269 u20 20) u84 84),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2384,(R Z6232 u82 82),Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z7029 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),Z4815,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6512 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z7237 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R (R Z7598 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z5030 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,Z5980,Z2016,Z2016⟩,⟨Z2860,(R Z6678 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z4030,Z7733,(R u79 Z334 79)⟩,⟨Z1301,Z5186,Z1301,Z1301⟩,⟨Z2257,Z6124,Z2257,Z2257⟩,⟨(R u124 Z3110 124),Z6891,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4638,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R (R Z5299 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2454,Z6310,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7108,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R Z5656 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7257 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R (R Z7286 u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,(R Z5735 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3765,Z7643,(R Z167 u20 20)⟩,⟨Z1168,(R (R Z5065 u20 20) u84 84),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z6019,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6743 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4178,(R Z7762 u108 108),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5231 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2342,(R Z6174 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4747 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),(R Z5514 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7148,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R (R Z7377 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4969 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1873 38),(R Z5822 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2756 38),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R (R Z7671 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1262,Z5114,Z1262,Z1262⟩,⟨Z2149,(R Z6060 u94 94),Z2149,Z2149⟩,⟨(R Z2987 u60 60),Z6820,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z471,(R (R Z4234 u20 20) u84 84),(R (R Z7802 u40 40) u104 104),Z471⟩,⟨Z1388,(R (R Z5253 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u38 Z2359 38),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3201,Z7012,Z3201,Z3201⟩⟩,⟨⟨Z696,(R (R Z4774 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1630 u24 24),Z5539,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6478,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R (R Z7177 u82 82) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z7479 u108 108),(R u65 Z63 65)⟩,⟨Z969,(R Z5002 u76 76),Z969,Z969⟩,⟨(R u38 Z1934 38),Z5895,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2826 63),(R Z6654 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3879,(R Z7708 u94 94),(R u86 Z281 86)⟩,⟨Z1289,Z5145,Z1289,Z1289⟩,⟨(R Z2237 u108 108),Z6092,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6863 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4498,(R (R Z7829 u40 40) u104 104),(R Z510 u106 106)⟩,⟨(R u124 Z1433 124),(R (R Z5273 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2397 u106 106),Z6256,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7038 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4821,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1754,Z5573,Z1754,Z1754⟩,⟨(R Z2593 u82 82),(R Z6520 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3437,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7611,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5988 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6688 u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7743 u108 108),(R u79 Z343 79)⟩,⟨Z1305,(R (R Z5210 u20 20) u84 84),Z1305,Z1305⟩,⟨(R Z2265 u60 60),Z6136,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3119 124),(R (R Z6906 u82 82) u94 94),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z581,(R Z4660 u106 106),Z581,Z581⟩,⟨(R Z1495 u94 94),(R (R Z5304 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2477,(R (R Z6323 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,Z5671,Z1799,Z1799⟩,⟨Z2645,Z6556,Z2645,Z2645⟩,⟨Z3496,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R Z7292 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1838,Z5740,Z1838,Z1838⟩,⟨Z2724,(R (R Z6603 u40 40) u104 104),Z2724,Z2724⟩⟩,⟨⟨(R Z189 u76 76),Z3774,(R Z7647 u108 108),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5070 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2137,Z6028,Z2137,Z2137⟩,⟨(R u113 Z2946 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,(R (R Z4198 u20 20) u84 84),(R (R Z7769 u40 40) u104 104),Z429⟩,⟨Z1351,(R (R Z5236 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2347,(R Z6187 u82 82),Z2347,Z2347⟩,⟨Z3177,(R Z6982 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z669,Z4754,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5525 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6442,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z7154 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R Z7381 u40 40) u104 104),Z35⟩,⟨Z934,(R Z4974 u76 76),Z934,Z934⟩,⟨Z1912,(R Z5840 u106 106),Z1912,Z1912⟩,⟨(R u86 Z2783 86),(R (R Z6639 u40 40) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7681 u108 108),(R u65 Z232 65)⟩,⟨Z1268,Z5127,Z1268,Z1268⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨(R Z2991 u60 60),(R (R Z6834 u94 94) u108 108),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z480,Z4316,(R Z7810 u108 108),Z480⟩,⟨Z1393,(R (R Z5258 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u38 Z2363 38),(R (R Z6214 u82 82) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3214,(R (R Z7018 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z706,(R (R Z4779 u20 20) u84 84),Z706,Z706⟩,⟨(R Z1655 u94 94),Z5546,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2546 49),Z6492,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R (R Z7216 u82 82) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z7577,(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5007 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1944 38),Z5956,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3886,(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z295 u102 102)⟩,⟨Z1293,(R Z5172 u106 106),Z1293,Z1293⟩,⟨Z2243,Z6100,Z2243,Z2243⟩,⟨(R u127 Z3057 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4527 u106 106),(R Z7833 u108 108),(R u15 Z519 15)⟩,⟨Z1453,(R (R Z5289 u20 20) u84 84),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6267 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4827,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1762 u106 106),Z5583,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2597 49),Z6534,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z7249 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R (R Z7615 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5042 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z2886,Z6712,Z2886,Z2886⟩⟩,⟨⟨Z353,(R Z4091 u76 76),(R (R Z7748 u40 40) u104 104),Z353⟩,⟨Z1311,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1311,Z1311⟩,⟨Z2317,(R (R Z6143 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6911 u82 82),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z588,Z4720,Z588,Z588⟩,⟨Z1501,(R (R Z5311 u20 20) u84 84),Z1501,Z1501⟩,⟨(R (R Z2502 u104 104) u108 108),Z6338,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),(R Z7127 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4907 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1811,Z5694,Z1811,Z1811⟩,⟨(R Z2670 u20 20),Z6566,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3505,(R Z7269 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1860,(R Z5770 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2733 113),Z6616,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3797,(R Z7655 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5104,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2141,(R Z6036 u82 82),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4209 u20 20) u84 84),(R (R Z7779 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1366,(R (R Z5241 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2351,(R Z6194 u82 82),Z2351,Z2351⟩,⟨Z3192,Z6993,Z3192,Z3192⟩⟩,⟨⟨Z683,Z4762,Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5529,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6452 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3335,(R Z7158 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4981 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u102 102),(R Z5847 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),(R (R Z6644 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R (R Z7692 u94 94) u108 108),(R u65 Z239 65)⟩,⟨Z1277,Z5133,Z1277,Z1277⟩,⟨Z2159,(R (R Z6075 u40 40) u104 104),Z2159,Z2159⟩,⟨(R u124 Z3002 124),Z6840,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z484,(R Z4396 u106 106),(R (R Z7820 u40 40) u104 104),Z484⟩,⟨Z1400,(R (R Z5263 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2367,(R Z6222 u82 82),Z2367,Z2367⟩,⟨(R Z3225 u94 94),(R Z7022 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z715,Z4799,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5561,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3405,(R Z7223 u82 82),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R Z7587 u94 94),(R u1 Z90 1)⟩,⟨(R u86 Z1051 86),(R (R Z5014 u76 76) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6668,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3998,(R (R Z7724 u94 94) u108 108),(R u15 Z314 15)⟩,⟨Z1297,(R Z5177 u106 106),Z1297,Z1297⟩,⟨Z2249,Z6110,Z2249,Z2249⟩,⟨(R u124 Z3099 124),(R Z6874 u108 108),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4550,(R Z7845 u108 108),(R u79 Z551 79)⟩,⟨Z1465,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6280,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4851,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,(R Z5601 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2622 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,(R Z7253 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3756,(R Z7626 u108 108),Z146⟩,⟨(R Z1153 u24 24),(R Z5053 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z6003 u40 40) u104 104),Z2107,Z2107⟩,⟨(R u88 Z2900 88),Z6721,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4106 u76 76),(R (R Z7752 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1330,(R (R Z5222 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2326,(R Z6152 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3139 63),(R Z6915 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4736 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z5426,Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R Z6408 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z7132 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4911 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5711,Z1815,Z1815⟩,⟨(R u124 Z2678 124),(R (R Z6574 u40 40) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3521,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R (R Z7283 u82 82) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4917 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,(R Z5732 u106 106),Z1822,Z1822⟩,⟨(R u124 Z2690 124),(R Z6584 u108 108),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R Z164 u20 20),Z3762,(R Z7639 u94 94),(R Z164 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5061 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,(R Z6012 u108 108),Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R Z6731 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),Z4146,(R Z7759 u108 108),(R u88 Z396 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2338,Z6164,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4743 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,Z5509,Z1519,Z1519⟩,⟨(R u49 Z2517 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7145 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3602,Z7369,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5817 u106 106),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3813,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u1 Z211 1)⟩,⟨Z1257,Z5110,Z1257,Z1257⟩,⟨Z2146,Z6054,Z2146,Z2146⟩,⟨Z2971,Z6812,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R Z7799 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1376,(R (R Z5248 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u38 Z2356 38),(R Z6204 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R (R Z7002 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z693,(R (R Z4771 u20 20) u84 84),Z693,Z693⟩,⟨(R Z1627 u24 24),Z5536,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3370,(R Z7166 u108 108),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R (R Z7470 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R Z4998 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1931 38),Z5865,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2814 63),(R (R Z6650 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3868,(R Z7704 u94 94),(R u38 Z262 38)⟩,⟨Z1286,(R Z5141 u106 106),Z1286,Z1286⟩,⟨Z2214,(R Z6084 u108 108),Z2214,Z2214⟩,⟨(R u63 Z3031 63),Z6854,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4426,(R (R (R Z7826 u40 40) u104 104) u108 108),(R (R Z507 u76 76) u106 106)⟩,⟨Z1421,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1421,Z1421⟩,⟨Z2390,Z6236,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z7030 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4818,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,(R Z5569 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2572 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R (R Z7239 u82 82) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7604,(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),(R Z5032 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2019,Z5982,Z2019,Z2019⟩,⟨Z2870,(R Z6682 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R (R Z7734 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1302,Z5189,Z1302,Z1302⟩,⟨Z2260,(R Z6128 u94 94),Z2260,Z2260⟩,⟨(R u124 Z3112 124),(R (R Z6894 u40 40) u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z573,(R Z4652 u106 106),Z573,Z573⟩,⟨Z1492,(R (R Z5300 u20 20) u84 84),Z1492,Z1492⟩,⟨Z2467,Z6312,Z2467,Z2467⟩,⟨(R u127 Z3258 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z5657,Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R Z6550 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z7288 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1832,(R Z5737 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2707 49),Z6598,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z174,Z3767,Z7644,Z174⟩,⟨Z1181,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1181,Z1181⟩,⟨(R Z2133 u106 106),Z6022,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6744,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,Z7764,(R u1 Z415 1)⟩,⟨Z1345,(R (R Z5232 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2343,(R Z6182 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6976,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4748 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1526 u22 22),Z5520,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2526 113),(R Z6432 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7149,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),(R Z4971 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1881 38),Z5824,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u38 Z2767 38),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R (R Z7672 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1264,Z5115,Z1264,Z1264⟩,⟨Z2150,Z6062,Z2150,Z2150⟩,⟨(R Z2988 u60 60),(R (R Z6822 u40 40) u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4238 u20 20) u84 84),(R Z7803 u108 108),Z472⟩,⟨Z1389,(R (R Z5254 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2360,(R Z6210 u82 82),Z2360,Z2360⟩,⟨Z3208,Z7014,Z3208,Z3208⟩⟩,⟨⟨Z697,(R (R Z4776 u20 20) u84 84),Z697,Z697⟩,⟨(R Z1631 u24 24),Z5543,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6483,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7484,(R u65 Z65 65)⟩,⟨Z1023,(R Z5004 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1941 38),Z5915,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2834 127),(R Z6656 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3880,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u86 Z285 86)⟩,⟨Z1290,Z5147,Z1290,Z1290⟩,⟨(R Z2238 u108 108),Z6094,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4502,(R (R Z7830 u40 40) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5274 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2398 u102 102),Z6260,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3244 63),(R Z7040 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4822,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5576,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2594,(R Z6522 u94 94),Z2594,Z2594⟩,⟨Z3446,(R (R Z7244 u82 82) u94 94),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R (R Z7612 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5038 u76 76) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2027 u104 104),Z5990,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6696,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4055 u20 20) u76 76) u84 84),Z7744,(R u79 Z344 79)⟩,⟨Z1306,(R (R Z5211 u20 20) u84 84),Z1306,Z1306⟩,⟨(R Z2266 u60 60),Z6138,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6907 u82 82),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z585,Z4680,Z585,Z585⟩,⟨(R Z1496 u94 94),(R (R Z5306 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u40 40),Z6326,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3262 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4898,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,(R Z5689 u106 106),Z1800,Z1800⟩,⟨Z2647,Z6558,Z2647,Z2647⟩,⟨Z3498,(R Z7266 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R (R Z7325 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1847,Z5746,Z1847,Z1847⟩,⟨(R u113 Z2727 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,Z7648,(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2138,Z6030,Z2138,Z2138⟩,⟨(R u113 Z2947 113),(R Z6754 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4199 u20 20) u84 84),(R (R Z7776 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5237 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2348,(R Z6188 u82 82),Z2348,Z2348⟩,⟨Z3184,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z671,Z4755,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5526,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6444,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7155 u40 40) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7382 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z935,(R Z4975 u76 76),Z935,Z935⟩,⟨Z1913,(R Z5842 u106 106),Z1913,Z1913⟩,⟨(R u86 Z2788 86),(R (R Z6640 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7683,(R u65 Z233 65)⟩,⟨Z1271,Z5128,Z1271,Z1271⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R u124 Z2992 124),(R Z6835 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z481,Z4392,Z7813,Z481⟩,⟨Z1394,(R (R Z5260 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2364,(R (R Z6216 u82 82) u108 108),Z2364,Z2364⟩,⟨Z3215,(R (R Z7019 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z708,(R (R Z4780 u20 20) u84 84),Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6494 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R Z7219 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3683,(R (R (R Z7581 u40 40) u94 94) u104 104),(R Z87 u82 82)⟩,⟨(R Z1045 u22 22),(R Z5008 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5958,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2846 127),Z6662,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3978,(R (R (R Z7716 u40 40) u94 94) u104 104),Z300⟩,⟨Z1294,(R Z5173 u106 106),Z1294,Z1294⟩,⟨Z2244,(R Z6102 u82 82),Z2244,Z2244⟩,⟨(R u127 Z3061 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4534,(R Z7836 u108 108),(R u15 Z524 15)⟩,⟨Z1455,(R (R Z5291 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6268 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7047 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4838,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5591 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7616 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1129,(R Z5043 u76 76),Z1129,Z1129⟩,⟨Z2084,Z5998,Z2084,Z2084⟩,⟨(R u88 Z2889 88),Z6713,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4096 u76 76) u106 106),(R (R (R Z7749 u40 40) u104 104) u108 108),(R Z375 u40 40)⟩,⟨Z1317,(R (R Z5218 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2318,(R (R Z6144 u40 40) u104 104),Z2318,Z2318⟩,⟨Z3124,(R (R Z6912 u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z590,Z4726,Z590,Z590⟩,⟨Z1503,Z5420,Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6344,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z7129,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,(R Z4908 u76 76),Z758,Z758⟩,⟨Z1812,Z5695,Z1812,Z1812⟩,⟨(R (R Z2671 u20 20) u60 60),Z6568,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3506,(R Z7270 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R (R Z7348 u94 94) u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5771 u106 106),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3799,Z7659,Z194⟩,⟨Z1235,Z5105,Z1235,Z1235⟩,⟨Z2142,Z6040,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4210 u20 20) u84 84),(R (R Z7780 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5243 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2352,(R Z6196 u82 82),Z2352,Z2352⟩,⟨Z3194,(R (R Z6994 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z688,Z4764,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5531,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3341,Z7159,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R Z7446 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z960,(R (R Z4984 u76 76) u106 106),Z960,Z960⟩,⟨(R Z1922 u102 102),(R Z5849 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6645 u40 40) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z244,Z3849,(R Z7693 u94 94),Z244⟩,⟨Z1280,Z5134,Z1280,Z1280⟩,⟨Z2162,(R (R Z6076 u40 40) u104 104),Z2162,Z2162⟩,⟨(R u124 Z3004 124),(R (R Z6841 u40 40) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z485,Z4406,(R (R Z7822 u40 40) u104 104),Z485⟩,⟨Z1406,(R (R Z5264 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u38 Z2368 38),(R Z6223 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3226 u94 94),Z7026,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z4802,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5563,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z7226 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R (R Z7590 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z5015 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2001 u40 40),Z5968,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6670,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R (R Z7726 u94 94) u108 108),(R u15 Z320 15)⟩,⟨Z1298,Z5179,Z1298,Z1298⟩,⟨Z2251,Z6112,Z2251,Z2251⟩,⟨(R u124 Z3101 124),(R Z6876 u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4561 u106 106),(R Z7846 u108 108),(R u79 Z555 79)⟩,⟨Z1470,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6283,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4852 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z5607,Z1787,Z1787⟩,⟨(R u113 Z2623 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7254 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z148,Z3758,Z7628,Z148⟩,⟨(R Z1154 u24 24),(R Z5055 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R (R Z6004 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u88 Z2903 88),Z6723,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4108 u76 76),(R (R Z7753 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5223 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,Z6154,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6921 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4737 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5451,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7133,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4913 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5713,Z1817,Z1817⟩,⟨Z2679,(R (R Z6575 u40 40) u104 104),Z2679,Z2679⟩,⟨Z3522,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3553,(R (R Z7284 u82 82) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R Z4918 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1826,(R Z5733 u106 106),Z1826,Z1826⟩,⟨(R Z2696 u84 84),Z6588,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3763,(R Z7641 u94 94),(R Z165 u20 20)⟩,⟨(R u88 Z1162 88),(R (R Z5062 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2128,Z6014,Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z6737 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4158,(R Z7760 u108 108),(R Z401 u104 104)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5229 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6972,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4744 u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1521 u22 22),Z5510,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2518 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7146,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R Z7370 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4967 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5818 u106 106),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2753,(R (R Z6631 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R (R Z7669 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1259,Z5111,Z1259,Z1259⟩,⟨Z2147,(R Z6058 u94 94),Z2147,Z2147⟩,⟨Z2984,Z6814,Z2984,Z2984⟩⟩,⟨⟨Z459,(R (R (R Z4228 u20 20) u84 84) u106 106),(R (R Z7800 u40 40) u104 104),Z459⟩,⟨Z1381,(R (R Z5250 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u38 Z2357 38),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3199,(R (R Z7009 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z694,(R (R Z4772 u20 20) u84 84),Z694,Z694⟩,⟨(R Z1628 u24 24),Z5537,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z6471,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R (R Z7471 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4999 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1932 38),Z5867,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2815 63),(R (R Z6651 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3874,(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z268 u22 22)⟩,⟨Z1287,Z5142,Z1287,Z1287⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R Z6856 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4458,(R (R Z7827 u40 40) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1424 124),(R (R Z5271 u20 20) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6244,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7032,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4819 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1723 38),(R Z5571 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2573 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7605 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1064,(R Z5033 u76 76),Z1064,Z1064⟩,⟨Z2022,Z5984,Z2022,Z2022⟩,⟨(R Z2880 u40 40),(R Z6684 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z4038,Z7739,(R u79 Z340 79)⟩,⟨Z1303,(R (R Z5208 u20 20) u84 84),Z1303,Z1303⟩,⟨(R Z2263 u60 60),Z6130,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3115 124),Z6895,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z579,(R Z4656 u106 106),Z579,Z579⟩,⟨Z1493,(R (R Z5302 u20 20) u84 84),Z1493,Z1493⟩,⟨(R Z2475 u40 40),Z6314,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4861 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,Z5659,Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z6552 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R (R Z7260 u82 82) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R Z7289 u82 82),(R u1 Z14 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1833,Z5738,Z1833,Z1833⟩,⟨(R u49 Z2713 49),Z6600,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z180,Z3769,(R (R Z7645 u40 40) u104 104),Z180⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5067 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2134 u106 106),Z6024,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),Z6746,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4194 u20 20) u84 84),Z7765,(R u1 Z423 1)⟩,⟨Z1349,(R (R Z5234 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2344,(R Z6184 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6978,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4751 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R (R Z7379 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z889 u22 22),(R (R Z4972 u76 76) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1887,(R Z5838 u106 106),Z1887,Z1887⟩,⟨(R Z2775 u22 22),(R (R (R Z6636 u40 40) u104 104) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7673 u108 108),(R u65 Z226 65)⟩,⟨Z1265,Z5116,Z1265,Z1265⟩,⟨Z2151,Z6064,Z2151,Z2151⟩,⟨(R Z2989 u60 60),(R Z6824 u108 108),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z475,(R (R Z4242 u20 20) u84 84),(R Z7808 u108 108),Z475⟩,⟨Z1390,(R (R Z5255 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2361,(R Z6211 u82 82),Z2361,Z2361⟩,⟨Z3209,(R (R Z7016 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z702,(R (R (R Z4777 u20 20) u84 84) u106 106),Z702,Z702⟩,⟨(R u88 Z1649 88),(R Z5544 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z6486,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7567 u94 94),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5005 u76 76) u106 106),Z1038,Z1038⟩,⟨(R u38 Z1942 38),(R Z5935 u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2837 127),Z6658,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3881,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u86 Z287 86)⟩,⟨Z1291,Z5156,Z1291,Z1291⟩,⟨(R Z2240 u108 108),Z6096,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6865 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z512,Z4510,(R (R Z7831 u40 40) u104 104),Z512⟩,⟨Z1447,(R (R Z5276 u20 20) u84 84),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z6264,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4823,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5577,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2595 49),(R Z6530 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R (R Z7247 u82 82) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),(R (R Z5039 u76 76) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2028 u104 104),Z5992,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6698,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u76 76),Z7745,(R u79 Z346 79)⟩,⟨Z1307,(R (R Z5212 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2295,Z6140,Z2295,Z2295⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z6909 u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z586,Z4696,Z586,Z586⟩,⟨(R Z1497 u94 94),(R (R Z5307 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u40 40),(R Z6330 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7124 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R Z5690 u106 106),Z1808,Z1808⟩,⟨(R Z2668 u60 60),Z6562,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3500,(R (R Z7267 u82 82) u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R Z7332 u94 94),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1848,Z5749,Z1848,Z1848⟩,⟨(R u113 Z2731 113),(R Z6610 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,Z7650,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5102,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2139,Z6032,Z2139,Z2139⟩,⟨(R u113 Z2952 113),(R Z6755 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4202 u20 20) u84 84),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5239 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2349,(R (R Z6190 u82 82) u94 94),Z2349,Z2349⟩,⟨Z3186,(R (R Z6987 u94 94) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z677,Z4757,Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5527,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7156 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7423 u94 94),(R u1 Z37 1)⟩,⟨(R Z939 u20 20),(R Z4976 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5843 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2792 86),(R (R Z6642 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R Z7689 u94 94),(R u65 Z237 65)⟩,⟨Z1273,(R Z5131 u106 106),Z1273,Z1273⟩,⟨Z2155,(R (R Z6073 u40 40) u104 104),Z2155,Z2155⟩,⟨(R u124 Z2995 124),(R Z6836 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z482,(R Z4393 u106 106),(R (R (R Z7818 u40 40) u104 104) u108 108),Z482⟩,⟨Z1395,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨(R u38 Z2365 38),(R Z6218 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3217,(R (R Z7020 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4781 u20 20) u84 84),Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5559 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6498 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R (R Z7583 u94 94) u108 108),Z88⟩,⟨(R Z1046 u22 22),(R Z5009 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5960,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z2847 127),Z6663,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3982 u20 20) u84 84),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u15 Z308 15)⟩,⟨Z1295,(R Z5174 u106 106),Z1295,Z1295⟩,⟨Z2246,(R Z6104 u82 82),Z2246,Z2246⟩,⟨(R u127 Z3062 127),(R Z6869 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4538,Z7839,(R u15 Z531 15)⟩,⟨Z1456,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6272,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7049 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4842 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z5594,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7251 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R (R Z7617 u40 40) u104 104),Z139⟩,⟨Z1141,(R Z5044 u76 76),Z1141,Z1141⟩,⟨Z2104,Z6000,Z2104,Z2104⟩,⟨(R u88 Z2892 88),(R Z6714 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4098 u76 76),(R (R Z7750 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R (R Z5219 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2319,Z6146,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6913 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4733 u76 76),Z618,Z618⟩,⟨Z1504,Z5423,Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),Z6346,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4909 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,Z5704,Z1813,Z1813⟩,⟨(R (R Z2672 u20 20) u60 60),Z6570,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3517,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7350 u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5773 u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2739 113),Z6622,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R (R Z7660 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1236,Z5107,Z1236,Z1236⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4211 u20 20) u84 84),(R (R Z7781 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5244 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u38 Z2353 38),(R Z6198 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3195,(R Z6996 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5532,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6462,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7448 u108 108),(R u1 Z41 1)⟩,⟨Z961,(R Z4991 u76 76),Z961,Z961⟩,⟨Z1923,(R Z5851 u106 106),Z1923,Z1923⟩,⟨Z2806,(R (R Z6646 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3854,(R Z7696 u94 94),Z247⟩,⟨Z1282,Z5135,Z1282,Z1282⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R u124 Z3006 124),(R Z6843 u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z491,Z4408,(R (R (R Z7823 u40 40) u104 104) u108 108),Z491⟩,⟨(R Z1415 u20 20),(R (R Z5265 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2377,(R Z6228 u82 82),Z2377,Z2377⟩,⟨(R Z3227 u94 94),(R Z7027 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z719,Z4810,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R (R Z7227 u82 82) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R Z7592 u108 108),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R Z5017 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2002 u40 40),Z5970,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z6672,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z4006,(R Z7729 u94 94),(R u79 Z328 79)⟩,⟨Z1299,Z5180,Z1299,Z1299⟩,⟨Z2253,Z6118,Z2253,Z2253⟩,⟨(R u124 Z3106 124),Z6883,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4564 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6288,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7102 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4853,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,(R Z5634 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2624 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R Z7255 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z150,Z3759,Z7629,Z150⟩,⟨(R u88 Z1156 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z6006,Z2109,Z2109⟩,⟨(R Z2906 u104 104),(R (R Z6724 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4122 u20 20) u84 84),(R Z7754 u108 108),(R u88 Z385 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5224 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z643,(R Z4739 u76 76),Z643,Z643⟩,⟨Z1512,(R Z5457 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z6412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z7135,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4914 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨(R u124 Z2681 124),(R (R Z6576 u40 40) u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3524,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34540 ok34540)
