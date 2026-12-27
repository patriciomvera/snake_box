import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31914 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 101159096746020) (lf 90117)) (node (lf 1466531) (lf 136352529055840) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 7822239238048180518958) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695729) (lf 909832139229970470) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 3441009) (lf 97860561813552) (lf 10403029131)) (node (lf 61026049810471) (lf 1080943082923098128) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443416787) (lf 9150539923744552026166) (lf 16443416787) (lf 16443416787)) (node (lf 7986798647) (lf 107764957872188) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 113262784528408) (lf 936857579513495612) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 16912449560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 131955623329876) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 1004423677142073424) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537319477269) (lf 927848737836482614) (lf 33537319477269) (lf 33537319477269)) (node (lf 35737953509409) (lf 131951865233436) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274535) (lf 860278798225293332) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 747678905225494548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3162443) (lf 936857579513495588) (lf 1597575)) (node (lf 127005875314855) (lf 1134986279256260624) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 8855301942174068244526) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663525072) (lf 936853737262678058) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 6979813424) (lf 1206980094371930116)) (node (lf 62125695688721) (lf 783718697226534936) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426781003847) (lf 116560715481146) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 1004411581708681284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981044251920580612) (lf 878304192388087836) (lf 9003002007648207601732) (lf 10182981044251920580612)) (node (lf 11511308769138242404392) (lf 1117024657037197336) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778319) (lf 963883576398102606) (lf 778319) (lf 778319)) (node (lf 974943) (lf 120953259155548) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 102265520914490) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 7084333443002902364200) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 990873288258060308) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 828743702276407316) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1613957) (lf 3342675) (lf 801731996492890150) (lf 1613957)) (node (lf 31339370061861) (lf 8855220860888101011472) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618231379) (lf 8855392014166615818286) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 115461539381296) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 945870276460675120) (lf 5301985295)) (node (lf 16308953267) (lf 1116988373152940056) (lf 16308953267) (lf 16308953267)) (node (lf 2031830) (lf 116561118134336) (lf 2031830) (lf 2031830)) (node (lf 8389615707) (lf 1062957271447494724) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 9003002015344788996178) (lf 14429642899)) (node (lf 67623924949035) (lf 7600842270470639566876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 105012756471820) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 747674506507878412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 1135012670153392192) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 8855274917277769089064) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 107764957872164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424553) (lf 8117504222524730900500) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 9002893904764476096550) (lf 13356032135)) (node (lf 12550758539) (lf 8855301925681393827856) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 9297996782744185028662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 990896933328093234) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512728588) (lf 107212852920344) (lf 1062950674377441336) (lf 10035389081661512728588)) (node (lf 16376070292) (lf 1135009369000722456) (lf 16376070292) (lf 16376070292)) (node (lf 138003407855771) (lf 9150548936441364922432) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 108858631249990) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85232590957988797898440714) (lf 927848737299611694) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 837755299040804892) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 882782499154460684) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 7748461250260765179916) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 138549740404776) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 129755190755364) (lf 7584210991) (lf 7584210991)) (node (lf 3277107) (lf 909818389160312868) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 990893079265738788) (lf 90119)) (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 9297978763947629002798) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184944) (lf 990896932522786854) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11476885643) (lf 3539313) (lf 101159096746032) (lf 11476885643)) (node (lf 96218744414351) (lf 756690501989793816) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 981884780768084022) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 122608834625596) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 119859854393368) (lf 114356189265980) (lf 12013723795)) (node (lf 1515577) (lf 116554675683352) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 14362083414) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 1098992671106433104) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 100066497658934) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 9150512887853136592924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 81368088805396) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 9002776801278559600660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1062960569982205988) (lf 1335443)) (node (lf 6715398561535624495238) (lf 702640713149677584) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223377) (lf 116559910174766) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 1062954526829281322) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 3416479) (lf 936856480001851440) (lf 86321394720901)) (node (lf 62126769446929) (lf 92365419511832) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134471) (lf 136351925076026) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 936856487451033668) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312389) (lf 13087506460) (lf 1098987168515031110) (lf 10537312389)) (node (lf 106115288719529) (lf 6715371533333206204444) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695248) (lf 9150666037728258162766) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 1099000919389798492) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489035404) (lf 1135009371618508858) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 8855220874082240544808) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 122605479460884) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 945837291111677972) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3359067) (lf 909818389160394790) (lf 1105927)) (node (lf 10920940896786848227366) (lf 100065222246416) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 102158438020455122562727954) (lf 9150548926545760272430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 12818645040) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 10939924496) (lf 1098992666072973360) (lf 13892722831)) (node (lf 133603213631667) (lf 12214255640) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 131954281152576) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 1099000917779185732) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 878307491728326696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 9150368772665060474908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 14966128703) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 76972793561100) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 14631067738) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 7822284270745919422504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441399517284) (lf 108858027065380) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 945837292588253204) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9664774276) (lf 3514795) (lf 909818391173873702) (lf 9664774276)) (node (lf 15906201741) (lf 116557896908816) (lf 15906201741) (lf 15906201741)) (node (lf 51132995625029) (lf 864791190456238134) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 1062954527366152242) (lf 16712114389) (lf 16712114389))) (node (node (lf 114908697059469) (lf 107214061027352) (lf 7674737348549831868472) (lf 114908697059469)) (node (lf 65424633258023) (lf 981890277923356696) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1080969471202164800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492541) (lf 1062972120894373958) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698127515) (lf 1080971124630487086) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465884) (lf 7600923335263932383260) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852630117) (lf 909832137485139980) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 945832894541742092) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1135020366734786638) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 9298113868637915480104) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 860280998456541222) (lf 16175194343) (lf 16175194343)) (node (lf 3424567) (lf 97859890708516) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 120952453562404) (lf 1106053)) (node (lf 30239724199943) (lf 819734300642705424) (lf 30239724199943) (lf 30239724199943)) (node (lf 8191291231262545068174) (lf 837765194645454894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1099000915765919782) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155085) (lf 3309941) (lf 945857082320945200) (lf 1155085)) (node (lf 1071961176664260774) (lf 864776894657298456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832803989) (lf 9298239977124063477814) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 120959097602108) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 136350381572120) (lf 8117504248913009967172) (lf 14161436819)) (node (lf 31339772715033) (lf 1080981565829988376) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 138553095848026) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606910172) (lf 115461539561554) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 1116999922186387510) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922744) (lf 1080949679992864796) (lf 140750441922744) (lf 140750441922744)) (node (lf 8121032807) (lf 882786897200971796) (lf 8121032807) (lf 8121032807)) (node (lf 3375385) (lf 891794094777827348) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 990907372917112868) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 92368640737296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178595473) (lf 131953073193006) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 12818284592) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 3383707) (lf 1098986069003108400) (lf 702640716170477700)) (node (lf 11216124835161333628944) (lf 819750793317302296) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14430036119) (lf 963872581281824826) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 1004418178778546244) (lf 17249018101) (lf 17249018101))) (node (node (lf 954848892909928580) (lf 981874339434151964) (lf 8117513262709334491216) (lf 954848892909928580)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 9298239993616737894484) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 134153237332072) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 13087801408) (lf 221199) (lf 221199)) (node (lf 125358554259650) (lf 100066832859176) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906726091) (lf 1098959680724262932) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 7748515297854340235284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3539291) (lf 801731997163995174) (lf 1171591)) (node (lf 58827831894059) (lf 7084387473004291375120) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 9150666020136072118318) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 860288695843356722) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 120953259130928) (lf 13892706439)) (node (lf 12416606357) (lf 1116992771199516696) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357895706) (lf 8855365002464456196160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1004417079401119814) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 1080971124227833896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 855786745484361882) (lf 100066027552796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 105012755988492) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 882782497342357516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 16107044899) (lf 1564815) (lf 1564815)) (node (lf 5436399685) (lf 9150449844055423057960) (lf 5436399685) (lf 5436399685)) (node (lf 16980484331) (lf 114362027737124) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 9003001981259928535060) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11275468932) (lf 3342691) (lf 936839988938145830) (lf 11275468932)) (node (lf 15839084684) (lf 131951059927056) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 116560447045686) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1004410481391730744) (lf 16443547861) (lf 16443547861))) (node (node (lf 114909770817677) (lf 105557411520536) (lf 8117513249515194957880) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 1135012667535654936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 9298239982621621616704) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1004418179181199434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 837769597188259894) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8855301932278463594524) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1004423672578670604) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 81367081975828) (lf 3285391) (lf 3285391))) (node (node (lf 12953329809) (lf 119857706958938) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173196812426) (lf 1080956277062631464) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 108856349163556) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 945863679390810148) (lf 1597573)) (node (lf 100617059377319) (lf 927820693310210064) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 105564793733166) (lf 1712209) (lf 1712209)) (node (lf 140753663541484) (lf 1004410480452206634) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 107756703416368) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 85768349646872) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206597) (lf 864793389479493690) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 129755190755388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496389) (lf 878297595318222876) (lf 945863680867319876) (lf 15944596496389)) (node (lf 66524816023593) (lf 1135026961187029016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 136355548954736) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1062964968028889170) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 12483584058) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 9298239962830412316700) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 1004413777510744084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277083) (lf 990873288056373268) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 134148204068900) (lf 4630683653)) (node (lf 57727112241189) (lf 7084333429808762830864) (lf 57727112241189) (lf 57727112241189)) (node (lf 131955422773392) (lf 8855364992568851546158) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 108864469516336) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 13087014947) (lf 936859778536783920) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 927837185984806936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644751572) (lf 1135009369001033786) (lf 16644751572) (lf 16644751572)) (node (lf 1153058410315284664) (lf 107764958167108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 9003002014245277368400) (lf 3691192343)) (node (lf 1531963) (lf 6715398554930970476572) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1117012562409160794) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 1099008059235991647) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 9297978760649094119464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 12818186276) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 7674737328758622568468) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 828753597881057318) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 105562780467216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 102266795671606) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 891817741525762098) (lf 16712114419) (lf 16712114419))) (node (node (lf 26939175854093) (lf 1116999919636250640) (lf 1099008059235991600) (lf 26939175854093)) (node (lf 12349489300) (lf 954865381221548056) (lf 12349489300) (lf 12349489300)) (node (lf 138003542139083) (lf 9150539929242110165056) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 990900782491205702) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 864786790463569966) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 860285394758287372) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 990868890009862156) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830105) (lf 16643981379) (lf 2214830105) (lf 2214830105)) (node (lf 180325276237892) (lf 117659019165736) (lf 180325276237892) (lf 180325276237892)) (node (lf 16980484325) (lf 120952655151140) (lf 16980484325) (lf 16980484325)) (node (lf 3326257) (lf 91262686642212) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2885804043) (lf 3244397) (lf 801734196187250730) (lf 2885804043)) (node (lf 26941189349415) (lf 9150512881256066826256) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 136351656640566) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 945860937456959544) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 286744) (lf 891820483057057852) (lf 3422724115)) (node (lf 135802102669479) (lf 14630469656) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 131955220676686) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 1098989372571549770) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 864791188510081078) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 116558702215196) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1062954524816015372) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 990873288056274964) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1135026965952036954) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 9298239969427482083368) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 882796792805621798) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506491) (lf 120952453464100) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 882806686598234148) (lf 155653)) (node (lf 1315073083908046852) (lf 138549404860512) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405666967755) (lf 819750796135940142) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722499121) (lf 1004413778718703654) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 3457393) (lf 882803388063301680) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1134986279256850448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916693) (lf 9298113876334496874550) (lf 14295916693) (lf 14295916693)) (node (lf 7986667575) (lf 107758515421244) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 116553870237720) (lf 108858631045180) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 113256140750872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 136353669906516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 114362027933776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 954870335600754742) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862534705) (lf 136349911810076) (lf 70922862534705) (lf 70922862534705)) (node (lf 6912794663) (lf 860280997248581652) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3244363) (lf 108858631045156) (lf 1204363)) (node (lf 100617059360903) (lf 6862891436130552741904) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 9150449847353957941294) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 945860936517435434) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3219847) (lf 129749620326448) (lf 86321394720907)) (node (lf 35737416572945) (lf 819747494782369816) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 117660227125306) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 909834889686761540) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 1098986069003403332) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 1135039055815114776) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 981897974907617358) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 122610311299164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084564) (lf 107214866743354) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 95668786282536) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1004423673115541524) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 8707691946493453205524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 828753594659766310) (lf 10000375941)) (node (lf 57727649128485) (lf 9150368766067990708240) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222141603906) (lf 9150539919346505515054) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 115455096930352) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 990906273405468720) (lf 9731956875)) (node (lf 12550824083) (lf 1135002771930857496) (lf 12550824083) (lf 12550824083)) (node (lf 2031828) (lf 117660629778496) (lf 2031828) (lf 2031828)) (node (lf 8389615675) (lf 1062972120760156228) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 878297596123529256) (lf 1098993765584797778) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 7822203199355556839452) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 105014501302310) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 76969035464716) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 1135012667535679552) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9297996775047603634216) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 107758515421220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 936830093333495828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342585991) (lf 3440993) (lf 891803992664358950) (lf 11342585991)) (node (lf 15771984011) (lf 9150449830861283524624) (lf 15771984011) (lf 15771984011)) (node (lf 8929206032956583854226) (lf 105565330604086) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 1004423675128807474) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 107213658325016) (lf 7305793459875714990136) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 12885426200) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 9298122889031309770816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 122608834904134) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 10537361555) (lf 10537361555)) (node (lf 1423172670715281436) (lf 8855274910680699322396) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7852597349) (lf 1004410478438940684) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 8117396131735627300876) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 981897981551394894) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 927833888658145320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 129749620613156) (lf 7449927727) (lf 7449927727)) (node (lf 3309875) (lf 936839987327189028) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 101162049536036) (lf 155655)) (node (lf 1315106069256880132) (lf 1135043456478969976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717199) (lf 7084387489496965791790) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225344864161882050265136) (lf 105014501376038) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624369291) (lf 3178869) (lf 882806686598234160) (lf 13624369291)) (node (lf 131403384971431) (lf 783712100156669976) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 1080963973644025910) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 111063492804668) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 13087014936) (lf 1098992666072973372) (lf 14161207443)) (node (lf 35737953558569) (lf 1080980466318344216) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053717661) (lf 131955757547606) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 990907379560972370) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 107214598307894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288176160) (lf 8855392004271011168284) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781927) (lf 105013293056020) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 828743699055116308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3440975) (lf 945870276460675108) (lf 1597587)) (node (lf 8486322024707362447522) (lf 8855139796094808195088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7583965201) (lf 117659421818926) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 1098983323848310826) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 3441021) (lf 945863679390810160) (lf 9731940485)) (node (lf 11215908654132681310224) (lf 1080956277062172696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577650899) (lf 138550948364346) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 1004417079266902084) (lf 16712130805) (lf 16712130805))) (node (node (lf 117108525670533) (lf 927831143905607708) (lf 8117504252211544850506) (lf 117108525670533)) (node (lf 136902151184567) (lf 6862945485923151052828) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600452128) (lf 981901273442500692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 129755190755432) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 12885426211) (lf 270359) (lf 270359)) (node (lf 5704818693) (lf 9150368779262130241576) (lf 5704818693) (lf 5704818693)) (node (lf 7181262891) (lf 1062954525352886292) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 990873288056471572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 936839987327270950) (lf 2617368583)) (node (lf 12416524455) (lf 819734303461523472) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222074355730) (lf 1080959575597514798) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 6980100144) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 9664225296) (lf 990907372917112880) (lf 11745222795)) (node (lf 133602945163411) (lf 954863182198259736) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694859) (lf 136352327729216) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 909835989198389318) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301653) (lf 11275624488) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 9297942725255005323292) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 12818645087) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1062926485121433612) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 14631329882) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 7896071247040891846696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868452) (lf 122608834625572) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326251) (lf 8707809040083765051412) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92368641507460) (lf 3539297) (lf 8707773021182350671910) (lf 92368641507460)) (node (lf 1392780) (lf 117657408552976) (lf 1392780) (lf 1392780)) (node (lf 64327672045651) (lf 8855301946572114755638) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 1099000916571226162) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940559) (lf 107214597963800) (lf 891813888269008952) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 105559559241752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 1116998268757999680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 1098987173548294214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 1116988376039227438) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 945860934504169484) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8707809035685718540300) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 963862685677174824) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 105014500917286) (lf 16175194319) (lf 16175194319)) (node (lf 3506487) (lf 101158828245028) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 6979813412) (lf 1138821)) (node (lf 56628540203047) (lf 837748699420622864) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 8855274920576303972398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 105014769352746) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944059559947) (lf 3342709) (lf 990893079265738800) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 10469212184) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 105565599039546) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 122610311200828) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 136352529055768) (lf 936856481612562500) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 119853210615832) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944732) (lf 16107044960) (lf 138553297944732) (lf 138553297944732)) (node (lf 1139548161054703836) (lf 115455701016658) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86322065875085) (lf 1135007172595253302) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 1116978477548699676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274537) (lf 1004410478975811604) (lf 7047274537) (lf 7047274537)) (node (lf 3424537) (lf 909808493555744788) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3260753) (lf 115455700910116) (lf 2483134469)) (node (lf 1384489) (lf 756683908678221840) (lf 1384489) (lf 1384489)) (node (lf 16107839694) (lf 136351119769646) (lf 16107839694) (lf 16107839694)) (node (lf 16577896691) (lf 107764957872176) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3408255) (lf 936857579513495600) (lf 1171471)) (node (lf 1466419) (lf 837765192095219736) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 990899682979577924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 981891931620196380) (lf 945870277937086544) (lf 1237015)) (node (lf 16711622825) (lf 756690505747988508) (lf 16711622825) (lf 16711622825)) (node (lf 843877) (lf 981902372954128470) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 134148204068959) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 954868679756505152) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 819747497601056808) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906726059) (lf 105014500835364) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 8117450179329202356244) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3195229) (lf 7453286337776762372134) (lf 1237127)) (node (lf 10994520702000933650442) (lf 102264245534736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361361107) (lf 9298239972726016966702) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 105015306321970) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 89619862126608) (lf 1062970465587003440) (lf 13892968591)) (node (lf 16443187379) (lf 1135007169977434136) (lf 16443187379) (lf 16443187379)) (node (lf 121510733439179) (lf 9150512907644345892928) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 945864786217418822) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261038683667218452) (lf 878301994572759086) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004372998078634) (lf 7822239228152575868956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 860278797688422412) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 891789696731316236) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 16107462768) (lf 1826959) (lf 1826959)) (node (lf 7047012421) (lf 9298023796645367906344) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091621) (lf 115461539381284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178801) (lf 1062930883168501780) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3211625) (lf 9002956955159259398182) (lf 1138699)) (node (lf 15839084684) (lf 136349106503696) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158293) (lf 117659958689846) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 891817741928415288) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14027071633) (lf 105564055535640) (lf 990893080071340088) (lf 14027071633)) (node (lf 101717107957927) (lf 13825064984) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 9298276011418640646208) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 111057654505546) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 9150449837458353291292) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 105012756545548) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 882786895388770324) (lf 3293443) (lf 3293443))) (node (node (lf 105563922071696) (lf 119859854442586) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 1116985074618466344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1004403883113906214) (lf 16040911055) (lf 16040911055)) (node (lf 3391803) (lf 111055640854564) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 990899676335603748) (lf 1138823)) (node (lf 96218610196615) (lf 79171279847440) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 7822284274044454305838) (lf 6510223439) (lf 6510223439)) (node (lf 132507124990160) (lf 891817740988891178) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 111055640952880) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 1080949679992307736) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206549) (lf 8855301948771138011194) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440393785) (lf 134153237332028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 9002956971651933814852) (lf 46731190542357)) (node (lf 66524816023577) (lf 131948912312344) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 138554572243056) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1098993770618060882) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 13087752250) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 936853735786283028) (lf 7584161833) (lf 7584161833)) (node (lf 3391773) (lf 81370840170516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3227987) (lf 765703199339659302) (lf 4630814725)) (node (lf 31339370061863) (lf 95667175669776) (lf 31339370061863) (lf 31339370061863)) (node (lf 131955422773392) (lf 9150512897748741242926) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 122608834625584) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 89619861536784) (lf 945866977925742640) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 954858784151683096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1753300) (lf 9298239979323086733370) (lf 1753300) (lf 1753300)) (node (lf 2056315) (lf 107759119622212) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1116982328255512604) (lf 1098992666073170000) (lf 5838675991)) (node (lf 33539064487979) (lf 6862972507520915324956) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1117024657037197408) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 666609713886167052) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 1080971125838446656) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 7084387486198430908456) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 105015306240036) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 9002902902068126203924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 7674728331454972461094) (lf 13355835527)) (node (lf 12550791339) (lf 7600923328666862616592) (lf 12550791339) (lf 12550791339)) (node (lf 133605092909203) (lf 7822257256844736544822) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 1004411580500721714) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898509) (lf 1134996725959720976) (lf 945853785262669874) (lf 44531361898509)) (node (lf 16376070322) (lf 981886979388424216) (lf 16376070322) (lf 16376070322)) (node (lf 121510733373595) (lf 9298113881832055013440) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 990900776048754758) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 878307492130979886) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 860288693293219852) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 76972793659404) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (node (lf 180326886932550) (lf 11275075624) (lf 180326886932550) (lf 180326886932550)) (node (lf 1135039063399416036) (lf 122610311200804) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 828753594659684388) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885902347) (lf 3260781) (lf 828755793951522858) (lf 2885902347)) (node (lf 26941189349391) (lf 9298086833846011674640) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 138550679928886) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 105015709335608) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 1335320) (lf 936856480001851452) (lf 5570207763)) (node (lf 100617327796375) (lf 786456) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 138552290541646) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 1099000918181838922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025429) (lf 12215148598) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 117658213859356) (lf 1564847) (lf 1564847)) (node (lf 134156258156740) (lf 1098983321835044876) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244301) (lf 81370840072212) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 131952334995552) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 6863008546213539004462) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1004410480183771174) (lf 1974385) (lf 1974385)) (node (lf 3522875) (lf 6979715108) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 891813885987192868) (lf 286725)) (node (lf 1315106069458231330) (lf 138551552344160) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967751) (lf 8855256906177794457646) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 945860936248999974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 3482023) (lf 936846584397054000) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 9150666003643397701648) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 963870382258569270) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 122608700391484) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 117658683621400) (lf 990902974870536252) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1135020364117164056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 138552693194836) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 122609505992784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 96716463925156082222497824) (lf 138548935098396) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911047) (lf 105013292957716) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3293515) (lf 936859778536783908) (lf 1335435)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 9298023799943902789678) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 990896932791222314) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940491) (lf 3375485) (lf 134148203708464) (lf 9731940491)) (node (lf 62126769446953) (lf 864783491727163416) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672278) (lf 12483035194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 909834883244310596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312403) (lf 878307490923020316) (lf 8117504250012521594950) (lf 10537312403)) (node (lf 12416639145) (lf 1135043453861691416) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 1080977167783559246) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1062970471157170268) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 1116994973108994106) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 7895990182247599030312) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 105013293416468) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 891794094777925652) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 91263492030502) (lf 13221601413)) (node (lf 57728185999397) (lf 9297942718657935556624) (lf 57728185999397) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 9298113871936450363438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 120959097602096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 114356189265968) (lf 9731956871)) (node (lf 16308986035) (lf 837769590141796376) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 119859653066816) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 1098986074036666436) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 9003074078436385194076) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 783712103512260636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 107764958093380) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 828739301008506892) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 13826023502) (lf 1269903) (lf 1269903)) (node (lf 127008023044231) (lf 105564391079976) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639371844329750628) (lf 122608700391460) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244331) (lf 9002947938064399990804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11342585989) (lf 3473761) (lf 7748542329347709157414) (lf 11342585989)) (node (lf 102816082649227) (lf 9298023783451228373008) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 7822284278442500816950) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 105015306682418) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035389090458612408334) (lf 95660598911000) (lf 7674728341350577111096) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 927847081589604376) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 981890278326222912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 1062958376529264710) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361547) (lf 981891932828155950) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 9150422815860589019164) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047258181) (lf 891817738975625228) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281792) (lf 828739304229896204) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 6509830169) (lf 113262784675918) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 8855364989270316662824) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 134153237332004) (lf 7449731119) (lf 7449731119)) (node (lf 3326259) (lf 91266444738596) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1062950674377408548) (lf 155659)) (node (lf 1368103) (lf 702640708586242064) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 102266258800686) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 1062954526560845862) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624500363) (lf 3228021) (lf 891813885987192880) (lf 13624500363)) (node (lf 131403384971407) (lf 819740897712504856) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804037) (lf 1135007169977778230) (lf 14832804037) (lf 14832804037)) (node (lf 16577880279) (lf 114362027737148) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 131952334995480) (lf 990907372917112892) (lf 12013756563)) (node (lf 35737953558553) (lf 1135023662652096536) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944788) (lf 14630518874) (lf 138553297944788) (lf 138553297944788)) (node (lf 1153060609606975724) (lf 990907373118521426) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 1080971125167358006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268019740704) (lf 9298113862040845713436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503777959) (lf 122605479100436) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 81367887380500) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 990906273405468708) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 119858445107246) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896947) (lf 105015306240048) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 3539325) (lf 990899676335603760) (lf 10537279629)) (node (lf 11216124835161333678120) (lf 1116985074618007576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430134423) (lf 927843784262795322) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 945863686705791044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295474325) (lf 927848736091652124) (lf 936859780147445834) (lf 14295474325)) (node (lf 136901614297257) (lf 7084306414808068325404) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 8855419056655101018196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 129749620686943) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 12886237248) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 9297942731852075089960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1062930883168428052) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 1098959680723976212) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 91266444820518) (lf 2617434119)) (node (lf 12349415590) (lf 8855256889685120040976) (lf 12349415590) (lf 12349415590)) (node (lf 120410953392339) (lf 1116988373153349678) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 129755190755376) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 13087408144) (lf 115455700910128) (lf 13892706443)) (node (lf 133603213598867) (lf 100062001020952) (lf 133603213598867) (lf 133603213598867)) (node (lf 104575551798932480008470554) (lf 138551351017536) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 1004413780866187334) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598996) (lf 13087604776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 6863008536317934354460) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 129755190755423) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 747674510937079820) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 1335392) (lf 1564823) (lf 1564823)) (node (lf 1035945575395639430) (lf 864783493874843688) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091627) (lf 111063492804644) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 9002956945263654748180) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11275387012) (lf 3162467) (lf 9002920926362240368678) (lf 11275387012)) (node (lf 1933482) (lf 119856431841296) (lf 1933482) (lf 1933482)) (node (lf 51132995624981) (lf 9150449851752004452406) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549861) (lf 101161445589048) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715085) (lf 102265520603160) (lf 936849884542795832) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1080969471201902616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1135012667535917120) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 1098987168514957382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 7896071240443822080028) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 945832893937762316) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1098955282677825548) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 117660831187030) (lf 10805813393) (lf 10805813393)) (node (lf 981897982089117834) (lf 8855401018067335692328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287)) (node (lf 3522871) (lf 4026925092) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 891820483057057828) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 864770297587499024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 9150422825756193669166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347153) (lf 105014769451050) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15944059559941) (lf 3252619) (lf 101162049536048) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 954848888546885656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 7600923351756606799930) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 12818645052) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 138549404860440) (lf 9002947964452679057476) (lf 1220629)) (node (lf 66524279136281) (lf 1080983764853276696) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 16643981408) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609204256988) (lf 122609640210514) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506572230805) (lf 1135014320695902262) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922720) (lf 1134992876326617116) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642341) (lf 891817739512496148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473689) (lf 936830091722620948) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 120953259130916) (lf 4630618117)) (node (lf 26940786663461) (lf 8855193839290336739344) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027440272) (lf 138550143057966) (lf 14027440272) (lf 14027440272)) (node (lf 16846332147) (lf 107758515421232) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3506559) (lf 990900775847247920) (lf 3154255887)) (node (lf 63225878470707) (lf 864786790262095896) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 1080966172667281466) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 990899676537126980) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677910035) (lf 89620667432988) (lf 990906274210873424) (lf 1677910035)) (node (lf 136902151184553) (lf 8855193845887406506012) (lf 136902151184553) (lf 136902151184553)) (node (lf 876645) (lf 1135024762163822678) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 134155384815720) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 105564055797824) (lf 778263) (lf 778263)) (node (lf 125357547602052) (lf 8855256902879259574312) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 122606686879780) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 882786897804951572) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3244381) (lf 828753594928267302) (lf 1368199)) (node (lf 10994736881380318601250) (lf 837748701971038224) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410819158163) (lf 9298276001523035996206) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 882810542271004722) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7600842263877932630150) (lf 107212048171024) (lf 1098999263142838320) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 864793387331960856) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 9298086860234290741312) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 945864779774967878) (lf 16846250203) (lf 16846250203))) (node (node (lf 1261038684137005078) (lf 878304193596047406) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1126004372998078618) (lf 8855256896282189807644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 1004393985764278284) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 936825693676109836) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 16107044931) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 113260972589096) (lf 7047094343) (lf 7047094343)) (node (lf 16175177957) (lf 115455096930340) (lf 16175177957) (lf 16175177957)) (node (lf 3244337) (lf 1098959680724336660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 93462515286058) (lf 2885787659)) (node (lf 1933452) (lf 138548129792016) (lf 1933452) (lf 1933452)) (node (lf 64327672045637) (lf 12214599734) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 1004411580903374904) (lf 2023543) (lf 2023543))) (node (node (lf 936836693155233932) (lf 105557613084696) (lf 8707854095871248138296) (lf 936836693155233932)) (node (lf 101717107957911) (lf 14227767320) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 119860592590926) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 122609103339594) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 864791188308672547) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 9298023790048298139676) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 76972794044428) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 936830091722522644) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1117012567442522202) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1134999473396383784) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 105014501015590) (lf 16040911023) (lf 16040911023)) (node (lf 3440955) (lf 114354578391076) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 107759119400996) (lf 1204359)) (node (lf 127005338443943) (lf 1080943082922508304) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965263) (lf 7896071250339426730030) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837136) (lf 1004411579963850794) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1206980094371930122) (lf 3506553) (lf 114354578489392) (lf 1206980094371930122)) (node (lf 35737416622097) (lf 1116978477548142616) (lf 35737416622097) (lf 35737416622097)) (node (lf 9003002017000365523092) (lf 9150449853951027707962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926621122665) (lf 891820491177246788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 990899677141106756) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 136347495694360) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 138555109113976) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 1098993765584724050) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 927848738104918074) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 6715398561528040243240) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 1004417076045676564) (lf 8121032745) (lf 8121032745)) (node (lf 3440925) (lf 1062930883168043028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155205) (lf 3277139) (lf 765703200144965670) (lf 1155205)) (node (lf 57727649128487) (lf 7895990169053459496976) (lf 57727649128487) (lf 57727649128487)) (node (lf 16107839632) (lf 9298086850338686091310) (lf 16107839632) (lf 16107839632)) (node (lf 16577880243) (lf 111063492804656) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239495) (lf 107212047581200) (lf 990902974870536240) (lf 3154239495)) (node (lf 12550856883) (lf 95663954444312) (lf 12550856883) (lf 12550856883)) (node (lf 16644751572) (lf 9298276008120105762874) (lf 16644751572) (lf 16644751572)) (node (lf 8389615731) (lf 122608700686404) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 990907373722501202) (lf 5838921751)) (node (lf 67624059232307) (lf 7084333436405832597532) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 1135039055815114848) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 8707529812508821061644) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 1116998271643877440) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 102265856147496) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 105015708942372) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 8707773011286746021908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 7748515307749944885286) (lf 11208417415)) (node (lf 11745452171) (lf 7896071233846752313360) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 837769592691966006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549875) (lf 936853737799548978) (lf 16980549875) (lf 16980549875))) (node (node (lf 44532435656717) (lf 1135014318145765392) (lf 891813885987225656) (lf 44532435656717)) (node (lf 134152768077972) (lf 1080966172666970136) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855819) (lf 963875879816708160) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1004423676470984774) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 7822257242551085383708) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 105012756185100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 7231952416195958210572) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 16912769148) (lf 4362346525) (lf 4362346525)) (node (lf 180326886932548) (lf 131952670539816) (lf 180326886932548) (lf 180326886932548)) (node (lf 1957999) (lf 12818645028) (lf 1957999) (lf 1957999)) (node (lf 3195187) (lf 91263491948580) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033517067) (lf 3342701) (lf 828755796904312874) (lf 5033517067)) (node (lf 26941189316623) (lf 8855401004873196158992) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804051) (lf 954863183003811894) (lf 14832804051) (lf 14832804051)) (node (lf 7986896951) (lf 122607895380024) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422773267) (lf 548888) (lf 990899676335603772) (lf 3422773267)) (node (lf 135801968418983) (lf 16107044888) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 119860995244116) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 945870283775557712) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069845) (lf 13087719478) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 119857237147676) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 105013292859412) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1062930883167944724) (lf 3260685) (lf 3260685))) (node (node (lf 1368227) (lf 131954482479200) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 7084369475098456277038) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946225) (lf 891817740720455718) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277117) (lf 134148203610148) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 936849882931986468) (lf 548869)) (node (lf 10773348921001831055364) (lf 1117024659922944112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 9150404811357684154414) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184976) (lf 1004418176765280294) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11476787339) (lf 3506545) (lf 97863514603568) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 9298239956233342550032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206611) (lf 8855401025763917086774) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 108864469516348) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 117660831105048) (lf 990906273405468732) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 981901273039798296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733455517) (lf 119861129461846) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653533) (lf 1062963874087403600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 981884785264377910) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241712) (lf 8043708243428550230044) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 860285395295158292) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 9002758786880050085908) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3342667) (lf 111057654333476) (lf 1597579)) (node (lf 127005875298439) (lf 85771570872336) (lf 127005875298439) (lf 127005875298439)) (node (lf 7584096337) (lf 113261375242286) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 105014769811498) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537246859) (lf 3391869) (lf 891820483057057840) (lf 10537246859)) (node (lf 62125695639569) (lf 11274616856) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248573974) (lf 131953878499386) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 1004413780731969604) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295408787) (lf 10940022812) (lf 9002947965552190685254) (lf 14295408787)) (node (lf 16711622839) (lf 6420223628153316507676) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 1135020364117311566) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 1098999268176199772) (lf 2105591) (lf 2105591))) (node (node (lf 990878240020267148) (lf 1116999922454822970) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 783718700582027304) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 81370840555540) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 909808493555843092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 882796790993518630) (lf 13221666949)) (node (lf 57728186064937) (lf 7084369458605781860368) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438002440724053245970) (lf 8855401021365870575662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 122610311200816) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 1062963868517138480) (lf 11745239183)) (node (lf 16308920467) (lf 864791188308672536) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 12885688384) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 1098986069003329604) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 864783498371137576) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 8855220867485170778140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 120959097626716) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 936825693676011532) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 14228414548) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 7600923341861002149928) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868458) (lf 108864469516324) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260715) (lf 8117513229723985657876) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92368641507460) (lf 3490145) (lf 8117477210822571278374) (lf 92368641507460)) (node (lf 8633913991695749628042) (lf 113259361976336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 7896071254737473241142) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 122607492726834) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 95662008287256) (lf 882806689014251576) (lf 9731956877)) (node (lf 30239992635415) (lf 963875879145439256) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 8855419045659984740416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 1062958370959122502) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550643867) (lf 107214061436974) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 105563585773596) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258149) (lf 1004411577950584844) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 954855486422417448) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 134148203995172) (lf 16175194347) (lf 16175194347)) (node (lf 3359031) (lf 936842186350477348) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 114354578489380) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 783705503086870544) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297862) (lf 7822257252446690033710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 1098983323579875366) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 936849882931986480) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 837755296490422296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482325) (lf 9150666024534118629430) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 115461539381308) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 131954482479128) (lf 9002902928456405270596) (lf 14161240211)) (node (lf 66524816023607) (lf 117654187327512) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510666338460) (lf 131956025983066) (lf 121510666338460) (lf 121510666338460)) (node (lf 1153060609606975708) (lf 1004423677276291154) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 1116992774085738550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115624272032) (lf 8043744272225569259548) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 882810540257738772) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3178833) (lf 114356189265956) (lf 1089541)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716473473078771728) (lf 11677728814) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8255332403) (lf 105015708942384) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 3359103) (lf 107759119401008) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 1134999473395925016) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577650887) (lf 9298113878533520130106) (lf 16577650887) (lf 16577650887)) (node (lf 16712130745) (lf 945863680263340100) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408773) (lf 963877533110681628) (lf 1098989367538286666) (lf 14295408773)) (node (lf 12953526441) (lf 92369446043676) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095471648) (lf 1080980466318442580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 129757338239080) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 12885450816) (lf 221207) (lf 221207)) (node (lf 125908377182341) (lf 7084369471799921393704) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846266603) (lf 1098983322371915796) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 7674728321559367811092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 1098969576328527910) (lf 4765048839)) (node (lf 1400875) (lf 9150404794865009737744) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 1135002771931267118) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681444) (lf 134153237332016) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 1098993765584617520) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1080963973643681816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 927847082797678656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 936857586962661446) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261025489527685140) (lf 981877088682983464) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260044443) (lf 7084369465202851627036) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 860268902083624972) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 76969840869388) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 1597536) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 8855301938875533361192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 122609103093796) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 8707854076080038838292) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11275468934) (lf 3260771) (lf 8117504232420335550502) (lf 11275468934)) (node (lf 15839084684) (lf 9664462864) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 9298023804341949300790) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549845) (lf 882810542673657912) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026940557) (lf 107214866432024) (lf 8707800052675719594040) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1116998268757737496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 9150666030031676768320) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 1099000917913403462) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 864776896805077020) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 990896930777956364) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 9003074034455920082956) (lf 3260675) (lf 3260675))) (node (node (lf 12953329821) (lf 1080981571400237142) (lf 12953329821) (lf 12953329821)) (node (lf 1053955576127045770) (lf 981877084186689576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 1004400584578973734) (lf 16040943823) (lf 16040943823)) (node (lf 3211577) (lf 107756703318052) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 936856480001851428) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9663873040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 9297996778346138517550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 882810541734133802) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 1098979471933243440) (lf 9887580933094851559428)) (node (lf 35737416622121) (lf 981870486713761816) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416725) (lf 7822284280641524072506) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 14966128700) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 756694358065217564) (lf 8117513256112264724548) (lf 15944596496403)) (node (lf 35737953443865) (lf 1117012562409111576) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297895580) (lf 16912449632) (lf 138553297895580) (lf 138553297895580)) (node (lf 1056887) (lf 1062964973599031378) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 864793393975787578) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 9150666010240467468316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 1004411578487455764) (lf 8121098345) (lf 8121098345)) (node (lf 3490073) (lf 945837291111579668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 1062970465587003428) (lf 2483200005)) (node (lf 31338833174565) (lf 6715398548333900709904) (lf 31338833174565) (lf 31338833174565)) (node (lf 131955422773392) (lf 927837187193028654) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 122608700391472) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3539327) (lf 108858631045168) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 11677319192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711868629) (lf 1116994970223116346) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 1004423676336767044) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910023) (lf 107212853477404) (lf 8707854109065387671632) (lf 1677910023)) (node (lf 1116998273120780456) (lf 9297915703657241051164) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 1080983764853325914) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 1099008064269221996) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 107215269396544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 9150404808059149271080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 105014769303588) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 9002893894868871446548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3277149) (lf 7674674288259443916838) (lf 1630343)) (node (lf 10994736874783047434250) (lf 8855274904083629555728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 7084387493895012302902) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 1004410480989077554) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1080971122617221136) (lf 134148204068912) (lf 1187857)) (node (lf 16443187349) (lf 12482723864) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439131) (lf 8855392024062220468288) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261038684137005076) (lf 864786790262095907) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1126004372998013082) (lf 9150404801462079504412) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 860280996711710732) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 945832893065068556) (lf 8657838145) (lf 8657838145))) (node (node (lf 1318945) (lf 16643981347) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 116559507521576) (lf 7047094341) (lf 7047094341)) (node (lf 16980517101) (lf 120959097602084) (lf 16980517101) (lf 16980517101)) (node (lf 3309873) (lf 9003074038853966594068) (lf 3309873) (lf 3309873)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 936842186350526506) (lf 5033271307)) (node (lf 1433647) (lf 927820694518611984) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 131953610063926) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 936853738202202168) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 107215269134360) (lf 1062950674377801784) (lf 1204243)) (node (lf 101717107859607) (lf 14362001432) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 13825212494) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 1062960575552520266) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 864791194952532022) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 113260167282716) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 122604942589964) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 945837291111481364) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 1135026963804553306) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 9150666016837537234984) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 882810541465698342) (lf 16040714415) (lf 16040714415)) (node (lf 3473723) (lf 115454224236580) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1098986069003108388) (lf 1335431)) (node (lf 100616656707719) (lf 1116971880478343184) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 864786792409727022) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 909832139498405930) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 120952453562416) (lf 1206980094170578948)) (node (lf 62126769446959) (lf 1134992876326060056) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 9298023806540972556346) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 891820484734795844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980732527781374738436) (lf 837759151358033948) (lf 8707854102468317904964) (lf 83418980732527781374738436)) (node (lf 11511056563710617518104) (lf 138546787385368) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778327) (lf 954876377143345230) (lf 778327) (lf 778327)) (node (lf 974959) (lf 120959097700444) (lf 974959) (lf 974959))) (node (node (lf 720662262378037388) (lf 963877535123947578) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 6862972514117985091624) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1004418175557320724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490077) (lf 1098959680723877908) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3293523) (lf 7453250308979743342630) (lf 1220741)) (node (lf 57728185999399) (lf 783705506442493968) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 954858784957300782) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 114362027737136) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 734172510832263184) (lf 1098989367538040880) (lf 5301723143)) (node (lf 12282388627) (lf 1080959575597105176) (lf 12282388627) (lf 12282388627)) (node (lf 16644751572) (lf 113262583201856) (lf 16644751572) (lf 16644751572)) (node (lf 8389615723) (lf 1062957277017636932) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 1134996726765027356) (lf 8707854110164899299410) (lf 12282159251)) (node (lf 32439015923739) (lf 95667980976156) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1135043453861691488) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 9002677717688710758412) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 1116999922857476160) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 7822257249148155150376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 12818284580) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 9002920916466635718676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 882796793409601574) (lf 13355901063)) (node (lf 15772016811) (lf 864770299735310352) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 9150422830154240180278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662549) (lf 945860937054306354) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398541) (lf 89620666875928) (lf 101162049568824) (lf 44533509398541)) (node (lf 16376021140) (lf 1116994970222805016) (lf 16376021140) (lf 16376021140)) (node (lf 120410684874907) (lf 8855401031261475225664) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 108864469794886) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 13087653934) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 8043618171436002656284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 882810539720867852) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 7305739392490930634764) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 16913031292) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 136350717116456) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 14966128676) (lf 7584211023) (lf 7584211023)) (node (lf 3227955) (lf 882796790993436708) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 8117504234619358806058) (lf 9597722763)) (node (lf 25841409253391) (lf 981863890047156240) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916741) (lf 8855392018564662329398) (lf 14295916741) (lf 14295916741)) (node (lf 7986798679) (lf 1098983324787834936) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570453523) (lf 1597464) (lf 107759119401020) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 16643981336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 14227865684) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 990906280049344592) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569883) (lf 927841589735833654) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222010417) (lf 10469769244) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 122605478903828) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1098959680723779604) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 136350381572192) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 100067235512366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 1004411579695415334) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309885) (lf 936846584397053988) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p31914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138a1d9c3a107650ec61d083b087e70e941f943ed874a0fb21f5c3a507d510462938410881f149c20744158a4e1052180c37906010c161bc8304860f0de4183445d874e11721acc37706b10d4e1bb835286a30ddc1a8422f83fa08ba115c1fd045508c60fe823088cb0e9c232445f874e117a114c1fd04510f361d183cc896b149425a42ff86f20bfa181c379060545660659158859f0804167426783fe099a1e7c3a3079d0f2e1d183ca878f0e8c1e343c987460f221f7c3a507dd0fc61d283f088c70e9c231439186ea0e421c7c375071d13ae29184ea89cf148c27344e58a461392274c52309d148de1d19236a41b0e9c906524f83de477a8cac379232949362f6861ea4970544924c8630f27226c3c95247851e033c0638066a48b135c0ea47a58f4a06da3e0c89b0f811fa644d87e8a487418432852418bda1862830c81711213e167c29060a47f07bc1ca523d8f1a224291dc58b0d710ee62bb83b8a47317342e9855ca46f01842c683ce8d93080436786c9059d48d606780cb005948ce2a78021045948c628d87570a5948be7cc909f03063d62915c75709fa046c55191c52455417636685090e1d11861d384609f0b48bc7c2847b20b948be239846f1f0548b61bd80c722e548ae0ee835b2453056c0c7511788e6445a88cc47b08e64462913c0c303a948960ef886b031e1e8640787a0a43b07ac90e50318d9e0d4a80dd03120323dcc236901a8a63146c29852238bd2179c2ae521790c6226644d88989547146c0ef84fd0a590c4e1899217154a0c3c551521786360c545d74313863a0c4c18c8ac6a28302b40d351219fa24484238914088c3190c2304ad1a42e2b42910c165014e067a839c75b0bae1c32830cf8720e611c4830521fa1623e7c23890ce88c30444230521d8a361d5c29691b90715486e1d285bd0ab90d561bb8354a43316a403a853f04ae21c43e5c8010f95485e90b8317061a2eda90bcbd1062231b2568cad1155a0c2c5775215820e118a909c0190042019a908c5250979483e02a822ea41b148c292845ca417162c2c38740a413096c1a942b983f60ae2903c2a1184548163678354a06340c47bb84691ef140c623b84712061480e6658b8306b632a28d9c75b23650e4e3ae8392a4030e9c23051ff91fe0c5c4d851fd807e01b28fdc30523f3050c036435786ee0d5a8fbc3770d9e0d5a8fac167034947ce0f680ad01e90a561bd8294a3e30dd40f7838ea3df17d42f8855ca3db343c68d84f11a2547ae3a386f68eeb0e742d5877523c947a601a91e2a3cf0ddc31a863906a547960fc807d04b1478e2b583ac902f217440b478d90ba1e323c7c8010f1d47862a5854d0db545762c6915c8f0710b40f480b510ca22143c180e4a3bf1d741ca51dd8e960e228edc51b0ea610b429751d983e20e528ebc5690dda17228eac7db0f11474e8e187590e8147461d185270a4a0f3a8e7c07d04ad1f6e45087daa39b0a6c1528a38a397044423242ef86e20bba8dbc36d236d0b2e016916105960c0a8e4c08507d9471e2929163005a058c0ea47cd91621f328e2c8610f3722a43cd51c38d961b242ae422d83fa08b28e0c08507dd45760fe915c872f0dd41cb51bf82ba1342209c52701a6104a8dec08507e146ee28d81eb236e14bc8dcc80b10cf21a443351b783d60e328dac3770dae46ce2f38740876b148c1bb86d90e8106a602383b4834f069c0dc81a8a36311ec07c8122a35f0c5c1888c628413159c10451ad811215442a7854b04ce05ac01651ab8d9e1d028d4c75b0e15469e43c87b2a34b210c4588790a347151c2a183f0a3431bac2e4519f8486081a8cec5470a820f2a105c1f50066082a8cdc1f5041521e644a8878a3331bb4329519782ee04c23b8c771111e194a8cac695028e0c0a410c821114220428c9c5fb086d46460778068a31f15bc01c847b0759463623980fb0245462e2b8820aa313077c0db852d0f4622c442f5187824646163da878b90fe1e2a8c1c82111421de28c0c185014145fe09d867722fb05548bdc6a722f31e5c434889ca2ef06f40dd82950e6e0c128b9c5ed052918861b881390cf20bc435380718fce22c444b406f80e2004403745cb874a45ca2e3c5cb0a6a171a30dc61b0e5218828bac5a70b9145ce2de808d07dd209636b8352820715742fc86350e810016002800322e50406081810103a9104e2fb841285270dec14947158a4e17dc20b47138e261c9438a4007800e000441251738c560ae28b8c5270825206e45088208ed31da440d4873800a000c8b847c391421f0a41ec77110791db63b68872a2e30cec31582ba8fc31dc43f0516f874212541d948258b4e0f8a3bac3e30eea1f223dec8a30f790a3e1bd828e8eeb1dd4412516d8e9a1a8a1dbc3a1076d1eee45087baa2d70e841da51698fbe1f1644a87c4a2cf21948b2c8850f05458e0a08145005945860a1813f00590e561ba8394a2bf02d414e80e4a2bb0184117438b86da0e2a8adc06300ca00b28acc72d0e52097414950f78c0a180c87b51578376070c0d251558e561ca41d183a5082d454e0fe80210a9e08c2103c1f5040d0b260fe854d059208c2463d14d1376231c150895aa29b45344b4829d11ad453e8a79151884e107467b514f9a2610a4538514d853e0aa4460514b80b201740ea4a43853e0aa45215149808a0ee28a3c1eb0711) (ReplayFast.packedGroup 6 0x45c2982c329072e1c9c3949304a61b1e840c847f98f3e1fe2456c15b0d8622b40c8530b84ba0a4a984c36f0fe21ddc1a3813305660c0a983c1c509d14c0e10c8291051e1cdc981530584320a54981c1cb0609498e0699262a603026c3c08818a5ff4a941c652fd808a0ee296ec37725b94bee01f91cf00594be690c9254a5ef01041d952f58bae1872971c1df02364b8c55152f382e60d52978c84510c54bbe08d818c87170e2c0c8879f10154b16962825b072a06e40de92c2a5db1cc494852eb8ec647620b2c16302ca456a054c0a9238d4afe0ad92bea5d3058c0b2802ca57f0d7c95f52e7827205528efc1f123bd4b9629892e3a492055a970c7270e5e1c4296fc68d0e814b76369835525b718f43a041ef83de4b663b18394a5af1db43d852d58e520a52969c05700d14b462dd8266a59f096c94881c523ed4b360ad835b03214b2e40e83daa593076c96385e386be178a963c4ff0e9214ba962c25b0e4a1ca41ab81c525211e0e1508782a5874a443988356a583056c95fc6c306914af60f587570a614aee3a5838b25731be495bc87f10094ad640f8864a567086418281cb22e5184642284a6836302cc0d88610a56307a4957c53124920552956c04507654aae0ad81910f36218429552a9a2ce14c2953c389254b49a40aa52a3a2c20c12950c0c107fd4a7e36c84eaa53b17542ae529b81560294016529989d613a42268516a52f04f425345e38d86056c1b784ff0e92077c28d885f10c21fc43cd887f06920d1c0c781910df21bdc8af80750b5218ac07c85c510ee1f0c3ed87ab04ae0ae434085e30f594a5602180b0859b1b4c0b582cd06b149f62f0829f24f94a4e063929184b60a4a93ed27d24da1832456c6f90f431e84456528f82be1b1c1a444d182be1342946c24f04dd4a2e06391f2a51301541165257a4ae14ba943c57707614a160b484e8a50716341e6528182ba13e493fc6c109a149c60ef9270a4d749ac30647198236063a308c349049e0a4a305c6110e32182a93ec1dd24ed49ee93992799016219c29852778eaa0e2a3c2c785101549d60638292a4e71d5c1c55271a3b647140c85265818e4992937c8830c1d49b64068888a4d7221c29852698f2e202a443c867110d1e1e3c380e4a4cf031c12d92658bda0a4a931c5f705250a162f28284a4c3093c92fc09124bb16fc137525b907a205292cd25524af1be490cc87f10c14826405886724611f2e3e587a8a3f71eb442f51e38eee217a8eec1ef072d473e028805303a947360db886c8f0f1e1c44451bf8bd6105244ac6c1112946ee05b80e4a36717ac30f51b19fde15bc7fe51a18e92467e27f9254a31711bc7c7518981960a3a8c0c5ed052145de3fd886aa2bf1bdc2b486f8a28f07e490c42cb86f20b2a568c51b231122de1bc91fa8a5b1d3c29648b580624602459c571233122c62b491a0915f0db48dd4621862a1882365c6cb23651dd603e877491530dec904431386262b42453c2a72399228e1b691dc91430e648f1489b8b56473a44ac51d237d223e0df9176910b00dc8c548698ae2466a104c1f50411217601c91b0909f159c8cf42b783f60ada101c1f504050e361b6838c84ab07e412a425983f2096212bc1f904ad203e0f3915e8a5f146c29742f186e20bc210bc1f7042d08560fb8214850b0dcc14243e3873a0f8a176c37105d90bae1b882ea868b0dbc1a2428786e60a1a141c373050508160fa820484a707e412942bb83f60aea223c36d228d0e261b68388870f0db41c3438586da0e121d6c39907590efe1cf844687370e6c1df4443873e110a225c39f089511161cf8444899b147426644d18a3a13423d1c80f0f452036407880c8ff7203c3fd47ed901e1fb23e8c80f0fa11e1e4078786836f21a40db479f90d21e7a400c869109d1e1643487848f2f21a43cb400f9002003a3ecc8010fb11ee640087b88f0320043c047e590021f923b9c85d0ee5216642e8858906b217441a477f90ba1dfa41fc85d107d220e4428882905b2214416481f910a207a3e7c8850f9d211644d8844903b226c40e487f9152229a425c8a910951fce45487f28f5b22c43d6477791621dda424c8b11091210e4588842905322c441447f191621fc23f3c8b10fcd058643f816090e321fc447485790fe215a3fec87f0ff9215644a88549047225441147d5912a1f523bdc8950ef520c645188308fdf228c3f747ab91421eaa3b3c8a10ecd20de45088368e4722dc391486f91661c8a436c8b50e451eb645787228a7f21bc29f47ab90da14fa3d4c8710a7d06de3d581b68f4f1ea40db47a38f5a06da3ccc7a7036d1dde3d181b682c31e640b0400f8eee003a3b9c773001d1dbe3b7800e8ed71dac00747678ece003a1a1c36f06850d1e1b7834686930dbc1a444cf8a3a133a252c51f0949129e28f84a687ff14841ff43e5873a0f921f0c39d07c111261cf8448a4ab146c29645298a3614a2295c51b0a550ee61d083b8a46307ac918503186ee40c21c9c3750725483e0fe920ea2930e848a4521b83fe486a902c377240948561d39214a3b707a48ed51b78eae46da8f2c5ab23c947261d291c8a397190c8e551bd874a46f28c7c399231d494e2b6820aa33b015c8ce51c1874a47020d4c3a1035145ce1bd9172a4a301148b5482586ee20928b7c04722dd0a461bd8290882f149c20b44e38a46)) (q (ReplayFast.packedGroup 6 0x21c43db877f1b02270c19982d71c1e4f141688ded1bea0ddc1bd8375193a193c19d835f0dda37a470685b304d24f629cdcd8113860b5c70793c505a237b46fa8db31c16159c1bb837b06ea4f549cd820527722eec3db87b506761dfc4388de90c9e16cc134835f27b3099c6a980730066027a9cdce0b273636ca9ebc7b510e2193a9eac37906ea1a5c19b49c386f20dd46f889c30d2e093418953d39c1a180470085c2a7a30de41bd837517fa0c5455a49c3938636cc7058df1048a0ddc1ba9383849a2eea4e1d3d105aa37b46f88db31c1609142b382051bea1ec43b6873f0e5a0dd419d8de903fe270c33286590cce09344a48deb27062f3c2cf86190b9e15f42ae53838bf618049c18e0c938736cc7058df1048a0dd44e153d19b66382c6f882450e5a1cec1ba8e0f0d721a7c4e1c24d17a1126624c83b0817b061c6fa40b98f1a4f346d9803703ea350c1bb836b06f20dec1ba81210246076405e8cdb192e306c63289b30cca056c09c8cd901724d7a05ec78d1b6600dc9e68123024207640fa8d4306ee0dac1bc837b06ea19a43378cf31386327c6378c2526be056c09c80b98fd606dc05e80b90ee54f3e13d8776a29312648a453c58c564f146f653cd81f603e47028ded27970ddc1bc93c98222190c16753c78b62176a9e2c37706f2188c31482cf022238129e1c09125194f061d68df69c0316a47008de8a77f38346fa873506ee1cb41ba8e0f0e1a1bb464f47d18ef6026a001c001000609648b482ba8e4733bc18a8c6a8507178414187d10e454ee67068df50e6a1cb41ba93b91c1d4ef66fa837f1bd54eee31580f927760ae43f187db0f1a222c090831b0ca14eee187830d024248f432853b98e1a1bb45e953b78ac24ed630085c49c030ddc1bd85a10b4e099c0468e008ef71dec3d953b388ce0ec29d1d3a3040d4ec63d8876d0f6621e42b3860127614616090918504114ec62e285390b3d4ebe2bc83b0a75b00dc0909185040d4eae396873b274e1ae29d4c63101fe0efa9d3c57909260ec29d2d19b274719449d0c8710f694e7e020916aa73b18ac328539b848637aa9ccc37906f64e5e02a8228a37f10c48df539586de1b0c3d653938fce200a9c8c1ff03fa0a4222dc45b09694e3e3af8618a5b7190496d538d8d861be2985c02d246a4c2a9c5c03704054e262bc9250a70f196c33591eea70b0a4c14a825f043a15729c1c5b30bb54e0639387370c314dfe33b813b094d4df60b986d909cd48663a49218a6f7079421492e4a6d3030c062802c8f0b1e141c6536382b61b0c1a3534f8eae4cf20bcc1db10be21943bb916502f2038299ec1e9085214c2993c1f1066a4c9a3fac1f1018e1fd499e52c589fe06423fcc13b0cee12923fac1f126da4d3c8ef80c7049e4d849b4820d25d61fe405692c5072a0e3c3a1832326c634ec69e8b91196a2c6c3fa8c8aa6c734549b18b7f194a31d457d87f586be4b049af87e90fe94d8e58f936317e94dde3f9886ea6c716649b152d98f721ea23fcd37703be05dc0f8936d25b24d3c127809123be4b149a487f916014de6159864705bd1fe63fc8ad6a6ef07c49b692d9269e02b4549537583e20e3a9b6c331264f1d841cb52d9a6da4b649a7824f012202b4962932717054dce2418130a64f4c9c0f28ca90ff3056c1af87f8915b0d7c45647f98ff24b029b6c1f1071e4db496c81e503e2031c9b4820d049e0c24191937526e607c4063936905164a429bac1e502724cac9af5373a6e631641af8b50a6e3218c432889911064dc4353537396a21d2427f925510be1fc49608c58a6e31c7c303536d815a4d3a96cd36d25b14dbe298935f0fdb1fb4435536d83e21d0c1ca52d983e2031c9b4820d25b20c8c1c7536ba2c200b415f8302a6d30a543948394a6cb0b0c1aa52d9a6c2031c0f883950e520a549b4915d266a1d8496c91df1a3a4d9467d84211a354da60f883950ec2477c20c93651a394d9e24084b4a6cb079429888630fd24d7c63d53638c4232329b0c1f126c14d3e0f8934f26c30cbc1c75351862a4d429afc315027219e4178535d86de1b0c2ef87aca6b7051c25a535989e22a7a9abc6c124ad4d560f28154a6a719dc351535182724cfa9a7d1d90ec6031c394829503e24cf48ef825f071e0c8c9078541269b176c13a410f82c6067a085c10f021607529a5c44d09814d2658084ff15254d1e096819ea68b00fc0985343827204ec63953418026006c036533f8e9e4abe0f292aea67b0a4c14787290bea0e5c1978323241d4cee0b3819ea6730ddc0b381d49a53059c1ab4a7994f2107c2158d2894f32a1420e8a78a66f1c9430f4b2594c6108c6694b17964a13c458b53358bee034c20a5315827a4c52999c7f3100949ce0f5927289a31b1c26853319a2a109c68c47f98ff20642997c0b703b6108c96392a9a2ce038a111c13d0d0606dc3f582ee819f033c1118294a3c707a495480e48f3b146c09d91e30a6105360ad836f03b61e740c580d9029a1e623cec79d029b1e4c0a653178bee4c5a996c6c10df14cae0aa87970fd54ca668a932789fe2e0a992c03f00d14c8e09f82fea64320b4432531f89f6079490cd25524321bda98ec0b7016a30ea92bc74924ad4c6e91a8294a6330e9c1d284e4836317740d8531781a60a5298ac68305dd1846308882aa62704f434191cca62305b40ea530f838a) (ReplayFast.packedGroup 6 0x3a1c76c92d706fe35940c48368a7db119c1d653e98f7208129f2c5750ce6154c2ed53e186ee0de49eec105059d4b5e0779324a30b04ec9a98f03a2f20542772cdf71b824f746ee4edf893e12fa769c3150636318a765c5750e1219ca72cc6dd0e123a1c76c818706fe0da270dc24b2731383e7078e1b1d72370475f8df71d3a15fc9cc824b046638cc73786010d3e081496b859e9c37383c6fb8e590c564fa47698dc71bee3b949f093e51d9616a49ec8e1a9da70f4c9f44e599c1e39646ee8f2b1cca00ec9e58edf1e063c4272ccdf707a6371c72c8ee500764f2c76f8ed31e0708cc23782070f6e205c4504edf86ee0de41bd8229045600748c24e0f9bee383c7818edea3d318047194f0386ee0de41bd8f031d8a395431c82cf00460074118854b04ce09b2781cdf707a6371c77293e11d964f641364edf86ee0de475c8edf1bba3cc47958e65073200ec9e58639059e0b54788801501ee008c6d2847123361edc3c68817024647a40bb83d11ae602c40778f029c1f383c75c93e9a7d237729f5c08304cd4fa601d873f0e5a4e641198619040e1edc3bf8df71dbe0f44781873f03a210cc21e841701ae03bc9ec8d731c4e4f7e03a809aa7b703bc21e4e0f86f20dec9ef93e327b63b1475f9399049601541198e331cde08c430085410a96153410287af0f661ec43ed88790eda167c34b93e908ce120424b8ead1b1e18c407f80371c1e0c5415c53e99d7e19cc36e93e90b8616a470b53db9bee4f6c1e98ee4a7d30ddc1bd8267010609d29edcdf727c23b2c9ec93db0b520f4c70d53dba7ca188c31893da9d9737dc1e98ecaa7b74f6c9f3c23327314f6e01d93e31bee0de41bd80550462150410387b30f6221e43b693db0b3e170c1e986970dba3bac76984810ce54f9601d839927c607ec3d487b9273208cc10453e386f20dec2be93c0a7c3169c01d8df723361ecc43c85c527b70f4c9ed53df9bee37049eec3d31b8d4f6e3008e38a7b30ddc1bd93d58b7a023413353d38f7208229e6ce0b077d4f1605c939f06f60de42a093c180aa08c29dfc7ab0f5e08129dec2a9054230629dccaff2327464c63c53ab802a0eda9cdca5914760a7c53853838a960fba8c9c30d062a332a8c2c54d059d452629080c1036d2846508830f1429383e07c91849c1b0fd406b91929c1720fc3db4e098e6a071c23f848d09cd37de1bc837b1bdb163403082309b0316c48de40bd88ce0eda05cc0b91bee02f48b78d809b6701a46a9c01b016102e66a98e09017a360405c8db308ea37b26d9cdb31c0b00ec2b98e01875a20646fec7b92335354e6a98e0a9beb12a425d4df18dba145a6f6ce0f05ae4ef46f84d53817a3604248916f1aa637da6f5c665098537a620085ca9aa702f46c083d31bfa130c02b91fd1a870ccc1264223833a04c205ec0bd08ce088c707847b25ee37da4e1c4d323791a76254849980ae0f32111c4990d6a0de41ba83371b6608cc9c587b310f21ad405e8467275e382c6fb8deb0ace11dc2388e091c0a18dc34e86730aea088c706469d9b66159c36e870927a5126605e8467022a4ebc6fb84711c0a4f2c16c40bda79a1a743da88711b6600dc3db878d024612644e18e0f017a383470087b310f202e46fa83610b91270e05c93c50ca60d846fa40bd8aea12646d98037017a382434e87b7102e123c1d893c08fd7188c15d44999b6602f4704855f0ae615c46fb84991c1d1a766d980372336157c2b9939f1bed02f66d981f50d3a383c4428db3279a00dc3db878d017a048a34ecdb3006e4e9c6fb85730d3a1edc8cd469d9b6615cc01b8699902e0eb205cc0b91be90a0e02b9190844738049da40b99b66382c2b38283006e466c3db877f022a0ddc0df81c706f60dd405c8ded0446354c0cf818316b20cec6f486990b66099c039809e8d3309d4111c0b91bda36cc7058567050600dc8cd87b310f20ddc1bd8223067637a4134808304ce38346f585a12769088e14180b91bda088c7078db31c16159c01b919b0f6a1ff43d787db279a0ddc1ba82bb06c618c40c38e051c12121c64b811b15a902e61118e0f1c1636cc1bb837505a64f2c6f88e05048a1a6405c93828d3336cc70582231c1e0b4c6f893cb1c0a159c141803723361edc3c693cd022a06fc0e3837906ea354c0cf8183169e0474091831508e22dcc9d58df68173088c7078db31c16159c141803723361edc3c693cd0172048c238846d1bee1a6470440b98446383c6d98e0b0ace0a0c01b919b0f6e061c1af8e09017211c46fb86998af24522111cdb31c16159c141803723361ed443887b70f1a1ebc41b93cd022a350c1bb836b06f20dec1ba8647278a0b8416f830905664f2c702918d08e60efc0c1817b0302194c4598d5306be383462b8c0b04d2088c6f4827b1bd50a0e6d98e0b0ace36044e1830905a237d46f6939b046608143da87fd27721a6419d82831bd11a661bb837906ea315c56a836326be04e40ec833d8fd61e5c0a842839b02270c16b8e0f1c164ee434e86991b66159c9cd8233040a1ecc43c82d11bda37d46a187350e5a0dac1bd8375049e4f54706870d277e38043768c25067a170c3008282a7ab36046fa837706f616cc13482671aa600fc039802327aa05dc0c48131092238229eacdb30066382c2b3939b046608143db877f013d4ee66d98e0b0ace4e6c11982050f6a))) (q (q (ReplayFast.packedGroup 6 0x16ac74e4049a796374c23785531ca236dc163855901720ddc1bd8db904f236fc3778dd7009201f46e68d810f920d741b08c0f0a0e2cea3e4c37706f60dd46058c1b06be141c59e4049817209e41cc820103ee0ddc1bd83750f92302c1af8b3d033a029c0578d7d005a00e409180490ece1e223e4c0b904f20dfc1ae83611b7a094c16887c91afa1e3401c81229bef0ddc1bd837518320d7460647d99cf237849e5800d1db235f41688dbd1b7e154c7288db71ba611bc31487d90ca23be46dc47d991261f6444580431ca236dc05c8735038e3a742d58dcd010a3604273819d0162035c6dc823b1bed3a763e18e511b6e02e470782569cf3154c7288db70b524f2c6e9846f0c5236fc446c6ed0ca6223443c91d69c1f09e46dc4ddd84f238c26d9c2831b8215946ee428386d20a0a6cac03d1b65356e00a802301610a0e6ad82831b4a383c74e8283279636542388f109b2b02e401d8d949c5f03dc7754e0f9d3a356c1418e2f1c1d39de40b918e9c1f369401d93cb1cee39e42388e0e9cef00ec9e582d31e223cc473b82069c5f02e411a8d85017208d47858e4f05a638ba785c0b9046a00ec9e5919b1cee390274ec2831d7139ee11a8e329cef18a423980fb0f5e1edc3da88370f1a21c41df918d0242194432981d90e8a45fa6bdc4730c5246626adc28301720b549f085530a8a0b446ad8d5f1cde010c11b82050f5e1ecc3e187d51ca2385c74080b91af6035c7198df784f20dfc1554d7b9c66394470b8e81017207dc396827906fe09b444d8e771d4617ec6c080850bb641740584d5b85a202e401d8d5b11261ee41038235046e38ba6adcd7305a24f842a98623020a0b549e580431af6356c7288f310ca639ec70a86ef1bee389273dce950c46194c3778e9d1cf63be605c837f04f24f4274ec0431bee391273bc279055939461bb837b27d5356e9e582d5020a35ec01d80b91ab6365611b8e0e9af7010c2338d7b08ce010c237847504463c2a6bdcf1b08d2088c7934d5b85a24f8431182b31ca2194416893cb056639442378e7885074f2c05c82391d3a00ec14182d527c2188c16882090f6a21c46ca8d6b1af639dc6ad4d9587ae1cb439d86b9017208341268d949cef11bc715c69f0ca136561bc837500de03bc1898e7685073a747158d4f007a0f5c1e98d9b05063652715ce9d007602e411c82090f6e205c8c78e2a9dcb00f41414e2b817208341bb83791c5635ec31c82cf002a00741698f369c5700ec05c823904121ecc43c87b7102e1e349e5837706f63b94715808327e2099c2d08ef923d311c41d64ef99e2e4ed47204e2ba7960ddc1bc8e231c5603ec238863902460b3c0bb83d7002a008c05880ef1c413b9601d80b9047208249e58ef91dca3c6c00a801d05a602e410683d71dfa03bc126806a9df31edc3c680b90b020ddc1bc80fb08e2048c0bb83d71df20b3c00a802301624fbc16991e8a7df03bc78451e9803a005405c820d1e6f09340364ef98c4618e41cc80b903ee1ebc41b87ab089216a42d584c51e6e360477c4e9d817208e41028d5f0f5e1ed43d987b10f861eec43887d50eda3a7475f91e91d7e02e42c08239041a1cfc39683750b3e4fbc76282d31d0239bc30c8e33049a0dfc5e74e9d807a4fc470b8e9d1c6602e42c0823904f2085415780491d53035c0344e9da7e2385c05c8581047207dc2fd8e330c0a09e47548215113603bc0278ea31d3a100421b53f384f238ca9f8c37706f616cc9f553efa7963ab434f86291cde0b447408d8f08e622ca9f6c4c707c94f9e2a68230a7c708149e2d1a70b89000e19d80029ad3355c9ec8d68a78318042cf539980aa4c9273fc2a105522ad2728ce7f05aa39428c8c37706f6359278fc55304cd3bae07d8ee586ee0de49e582cf0c723c6a76cc0f901f636ec9e58dd29cb31a5c3284e1b8076383e10386990f6d37de0ce84910261359613a826b0b66099a423c48124011f2e2d587cb23c902e69e280b906d30da42b385651b810da675c85731bb902e69e280b91c1e3b944238eb91c364f9c01d82070f6a1ff43db877f1cf60de41bd80551c9208c42a0854b0a9a35946fb85db0dba3a5472c837f0e120d941b48f1f030e06246d28d7305aa09a4732833b1c4d37de2eb878d007637da769c0d726493b3e25a84c09bef3a5472c867308ce125c240848f1b4a3c4478f80fb030e048a6b2ce491cf60ddc39f872d0e760dec1ba86b90cca176c30f8d651ae63a54135837f04ce3334649807306be027a6b2c03d2321211e05c93c51dca383c39683790e760dec42386971aca1ae42ba866527ce3b3c6fb854b27813b3e9f3803b040e1ec43b6837906f64f8c2cf80550bf608c4739c54b0bb5359670d80b8908f39cc6b2482d905a211a739c0b90c8e0de41bd80551c3608c42a68e5985c24f8416d4e398caa4fa44494df79bee3a742bf82050bb61ec42fd876d0b3d359605c93c51dca383c6fb837906f60dd46b28e9d1d8a15fc1ea85751d524e6402a8e1b046638cc1188e6f0a96153471c8673040a176c233849709021edc3d885fb1b1e3ab43c6876d0b3e00dc07d8ed3024138e636e87091d023acc1bf82050f6a1ff41b481870312363c96b8d5e9acb37dc1bc837b00760f4c1eb8eeb1d9e15d49cc80551c3608cc71c82311ce6081c2a687b70f6a205c3fe93ed0ce61b7472c87091b2a) (ReplayFast.packedGroup 6 0x1ecc43c87af0fb61f0c702822302c2360c9f88e511b5616846c293b51b49058619d816104aa094c29e87dd801a0aea0b0c7dd017103f619d87fd06c6078c3a5838d1016200c0db87ad01fa01ec3608160844700ec2b9919b0f6621e43da87fd0f6e1e343d787db0f860c2405c837701f211c423b87e506760adc8f282bb05ce14f4311825504b209e413f807b04461fbc40986e9023a046c1b181e325fd20fe3c98154823b0ddc1ba811d06c22b52409c36702362b823f7c6dd0b91088e3f786b5044619ca3f7c5430aea3c9477b89c31e2d088e18486dd06ce046c0c082231a8e1c246a647e5807615cc8cd87b310f21f9472885a10a86154c3f193f11e561cfc39683d70c324f6c78347e38b921b743f147e588ee11c42b98e231c4a18dc35a87e50ce61b743848e290b9216842d389c31c3d1f962b980b90a8615d44e18e271c52387c11c85a727c60f5c2fd93db1c411f8e35a86728fbb09e46c247d98076380229fc5fb27b6397203cc80d113d00160248dc11aa200146df8dbd1b7601e46be82d71bca15bc31587d90a7e36dc9f88e511bc21684446453f9b7a0b5c6f287d90ade010c6df873506ee1cb419d853f01ee03fc6e987dd26e60674096870f195d1f761bb83750dde375c0ce848916ba0d8464b453f867618ac15d87e30fbe1f6c41f87c5111614fa3ecc04308ce2d3229fc6530dda1bbc6f08dd723ca37346c084c509a611246e940799b7a36ec0df81c7022a0b7c03c81a30d6a14fa2b5c2bb0fca1ea229fc48f098501e66de807908ce1ad42614321901a0e32111c0b906ee0dac1ba82e7036e202c56a8adf0ea20e3203cc0f91b7e02e41bb837b044636dc19d80790c62374c6dc8279181e2cec24381871bad0c7e2df826c80f336fc07c82231b6e0cec01c8399017207dc1bb837906f60aec3f187df0fca1e343e28079024647946e981871b9a375c26984871b0246f462d8c0f1bc21684109856b0f51088e9f88e511bc216842b5853e80f336fc40c8841089201e411188a11bc1088e26287091b02375c2638dcc80f302e41bb837b06ea22846f093f11b6e36e419d8279182e2cec1b08c0a809707dc03c804b001d00166a8822300090a0e083813084470c7c2338dbb01720b94184837706f20dd46df82d905b60c846e981070c6e118c11182831b6d088e0218735038e4f6411184e8864302e4172863101fe0ae43ee87ef1b7208ec1bf8320863f0c7c6dd80b905ca0c241bb837906ea1a64562831b18ae204c637864b1bca1f646e98dbf08d20d7c6eb819d169d204e6f08dbb0dba36fc16d833b0fb236dc6e988130c6203fc43b87db05712b1634b869900860c7c2338dbb01720b945628de5169b11bc23a8dd31bae041c1114ac59bc2119c3ec8dd30c6203fc23482b91bae1f7c0ce8879158a36fc5a6833b1b6e39442a185530ce52d361bb837906ea315c630836116992b161bb83790dba36fc4098db706762b12409c56b1ca216842e447d99bc2119c39a872d038e041c31b84630fb2375c27493d91b6e1c441bb83791b7e1bc419d8c608fb306746df87c986ee0de41ba849b96a2318c1ad8c58863f36ec9f88db701720b941bb837906ea36fc141cdb906760dfc62b40059b7602e41728d510e6a071c00285370ad615bc6f08de505060c7c3e48d7d0fb2204c6e9849b01fe375c27382b91b021f8c6e6883f098e11223e4c0f9007204848ea82b8863f4fc46db80b905ca0ddc1bc837506360c7c62b4283a7e236dc141831f867636fa141c37706f2317c3348c5a800b36ec05c82e506ee0de41ba87c9000a0a0c6328c5b0636320418f86651b7e0d74641431f86120b6a141cdbb0f9235f400284971bca0a0c2418dd2850718ac05c82e506f20dd407f82b90fc61f6c41f888b0892194c328831b025a12445a784f91bad00166be80b905ca001407f8dd30906204a002cd7d01720b940028db301720b943158282800b02e41728813092e379400287dd0fde36e411d831f06fe36fa6d9cde5092e204e1bc8aca8fb30de42458aca8f93045434cc30905b10a0e15c86990fc501269e582831b6637046a88dd30092379416a82d31afa36f46df8e2f08e21f246db87d91b7202e41bb837b06ea09e41bf8c0b18362cf41af866f18491f666be8dbd1b7e1f246db81bf038e068c6de80b906f60dd46dc827906fe123c60d453f80720ddc1ba83ad1032204c3c78879024617240c383610a7d1f2601c837706ea4fc47288de11b7216841bf83ad1032204c3c78879024617240c3853f86be375c2478c9680930a0c6d98d512796374c6e0804927c235f429f8db727e236fc6f08d7b1cee224229fc2832796374c3148db31aa23704237804927c235f41bb8379059e03dc00e853f0ca619443a2803901721cd40e3837b06ea1f243ec8de11b021314273844909da21043c78123024207644568dbf1b720d8413c8c0a8fb30a0c9e58dd31b6635446e0804927c235f41bb8379059e03dc00e853f1af636fa3e4cdd308de18a429f86530e6a071c27587c90dba00e43c5883d024611240bb84f90a26375a3e4c815231d14fe2378629073202e40fb888b10e21f0c41b83bf0892127c262853f237a3734707889a8a7f02e40fb85a10a9614fc1e685831b8d01269e58dd308de18a42a98e511b6e39e46f087d90092194c4458837089213148de8dcd00fa)) (q (ReplayFast.packedGroup 6 0x2bd42208f15241a18dc38640bb817602fc3b3412182422a5c2918ad316321c2479a916f09223af46aa8b0708de3c52569c121152e12446b98d5515ea110478a4121960236a454b87091e6a2b4c09092fd1d7a11ec57a412188ce3cd454b8121091a3af2090c5250a4600e42b7918f103220543c788710242194c07b80fb0c46119478a4ad39d2e36a40e081c91aee067c0c18a92884b0aa42124a979b163c8c2918adb152e2b4c0e081c905ae068a6d2d2b70de9362e6c58da91e6a3c8c2918adb152e04b46aa8e971e2a1bbc2358b0c9b173c8c2918adb152e07040e481150345361e34b84c09aa314942918d5095b71ccc3958adb0e1d360e91e865295d304b40d14ad38e562b4c57487330e1d35f6181830505822c76110855c95d33c8c5748afb162f13c45804ae98a462be2569cf230a462b4c56d8a97952e2ba458984ff16312ba627984f9163d2b6e292866f15b52b4e73e8f230e66073c39585250382072439c8e97072e068c09682d506060d545698adb8cca12f2569c52315a62ba456d835d16312b4e2918ad3163e2bac56684f5061e2c243348b1c95a713c42778af115a62c341878669162d35e624882e09ae7149457b4d6f8c3235ae2bb939e884b1d542ef81e7084a35a66b4838c910f221c3074d69a4de20226b3c3c9078e00442a0916a9abb041c2324d598e1214326aac5250a4635526abc63724193556083845e9aa30e9c8e54d4f9ace48dc6aa4d4d8a46149c2d883ea9a8f015c1e446fb8e921bea6a0c13b0ea20c6c97f4c818db205cc1ab4c6586c20d7c56a462f8c5e1b0c15d4c6183fa093262fc0612505303e28d84fb0c9614b490b86a2952f2a5c9ac8a98973f1d6c8d548478216211a5a6cdfd10812d0e03b93ec8f17048c3c5877c8f1320dc3c44adf83064632562c6cd09c5270e0c191872335227e2d883ee913716f41f8488d808a15dc13a48138666130a2e2c5a70ed61fbc70685c48fdf01dc04d47eb89861f143af87408fcb14340b485168fc7143428b87df82d213aa3e2c4c30d1212ea3dfc5a70bfe17123dec6eb0a051dae03b85a707c51ba632886970c5203ec76f83be8dcb0bcc117462d8f7a1daa2e1c78f024114fe336870c8a6f1a549ad438b8a86150420083cb00360fba1b3c26102de0d4215bc0ff05760adc8cd4259806e0cec07c82590f8e1f0c3f087af057614dc8cd42af842a0abc3ea87be84ab496c1d6407b800a09541b3807a86d71d441c480790d450d9e2b9803b08ce380212ac07b000a01246af8e550172363c1b380f9006e3a041b5919b0a6a14dc2b68ebf27e2385c19d938b0576083c3ef87c504a90dae7408e551b1e03e401b84670f6e1e3409181871d66123c16f4367817239ec07c803706ce3b14740820301f2119c3d787b70fb61e3415c81230c62061c75684871d650d9e2b8862b040e0ae415bc7db0f5d0ad60118266830307741c540fd81fe03f20b0c5730076466a07ec631089101ee002804900f63a046ae803b0ae603f43db881703023a6445081811d3200ec2b98d8b01fa1ecc43c847108f63a3c74d863702c2385472885a10a861f8c16c41619b1611ec74d84711d1e18dc0c08e99007615cc07e87b310f21ebc3e180b903ee16a42e486dd05b21ad4339854302c23a2c6ee889a842745244364181807615cc07e87af27e238543dd87c3017207dc74a82390b0238c413c889b042a3a2c02780850b623a1c1f7840107ae3a320b0c47108ee3a3c4e18e9081fb02e410382351c6101ee0028049037e071c07e8d5f1ab2353c0cf803b0ae603e48cd87af0f6e1ed43d987b90fb61e343fe887905b20b7c0b082bb0c4601ec6bc86b50aea3b2c3398d6f0dba061c1b3407b8fb603e415d86230a7a0adc3e183991a8202e40fb837706f601ec6ab8d6922ea171436e86b50ce6150c1338d7300e6165c3b382111829058607c839906f20dec1ba833b1aae35a40c0812308e211dc6b58d6f0c6e1ad47658d7922ea0d7459e8161169d060619d8d691aae03e41cc837906f60dd40c3835f06b635bc8ba8d790e1231bc6128161856a047605c81f706ee0dec10982110f521d9c2d0807304cd03f6002804902c2363c01b8e551a8a02e416c82df0a7e170c75f856d23361ebc3db87b50f661ec43e187db0f1a21e43b6807b1c2e39442a185531c6619cc11a86971d7216049e0407b8ffa0c2407c80b906d60cec2d4818105760adc12a82590dd21b9431682e704f20a0413f807b10da04740db81d901f9170e9f885751c2e0cec71980f901720ddc1bd823504f24e2c5cf87af06661f6c3f586728a7f363c05c8377037e071c1bd86dd0a7e3afc9f887091c2e3acc0d1833b030e4fcc59d453f806e35142b6919b0f5e1ed43d987c30fb61ff443c81811c2e39442d08e330b86088e3008eb8830303e405c836b067616a412a825905760d941b382b70b860a0413f807b0c5a18bc3aa818105ce47320b0c03b0ae60b6416f919b0f6e1ecc3c6887902c2361c11187e508e211dc72f8e610c6e1ad429f86730dba1c2473485a90b9114fe2ba8e651cd216a42e283d70a7d1f966c380b906ee0dec35a87e51cd215d43f787090ce618dc72f8e2d01f609e40918c0f06be31123f7cd87017206fc0e3837b1cc2068c0c38b4304f238b23f2c24f063d088e01d857323361edc40b87e50759058601d85732336) (ReplayFast.packedGroup 6 0x35443fc86e51b2e36cc2458d9d0c523522245c3a1048a159c01b82070f6a21c43d781f51aa21fe41cf8dff03fa02ec3d585a10b4e3ba42bb855d0c72352434f81d388e619420e7cdb31bfe015439e81d3039e1ce4159853b060608bc11882930ff63524245811505b1360e0fd8d828917372c2b3823303f602ec1cc84411a9e122c3fc86311b071284766839d040a1ebc3d585a704d23ba23fdc64705b514ee6d98dff1aaa372c3fd8dff0496015429285230ace00dc71d8243040e1ebc3ed853b0c4618c43fc8465002a01b26b9cbf108362f926b7c2431c751fee6ff8d7708811b966d986e4897314942938daa817715fc2c0857d017612e46c18db31bfe164e0208d6e8a6702ec2498d72897315fc2c084b90a66119c23d84711a92355c3fc4533817615fc2c085331a92164635a885c8a770b8c1798e5b01f20ae2299c4b9007214cc3fd44b98afe160405d84410ff636dc25c803b0ff2352423785338a6614ec2c88593274536d69d082068dcb37fc12580550dc936ae72d92371bdd1fe629285271c0e48dc76b40bb8e56149439c87f90175367e33484ba9b3b124c6c5c72b0e724ebc6c54d99892e12ea6cbc5250a4e39d491b8df29a9f14942938d4e9aab092c90747fb8a4a149c3fd44b98d6a149424b84b88917122c6aa4d8d8a46149c04283f29acf12046ab4d4d890e355a5a1c6290ca122866ac83d31b2d0e661cc8d4d07321284428c09104dd213e019884e87330e6422080bf892202fa410c3d307ae356476847fb8b0215fc6da92371b9518be0f5875708bf48241c644418ff611046c983d300951106317804b07aa36721ccc04b0732368c6cc844108be1fee6ac8d9688bf0f4c6c944418a4a148c293845f1b3e131c2208d971a0e0ef467a44418a4a149c6b343998732125405f439990a21fec0258db708820e642b28035114220847788efb08d218a41d6881116861eac0fa8dce9687149429385810afe380c91b8ecc9043012c2b28d8d006a11a45a18821075936360258db71b19228642887fb0882012c6db88a11b1b35641e98ed691431fec6c68efb10a21104025853d006a159423488a09b1b21443fd8441006a012c2b28469075a204441b872b0a4a1ce407e8d8d1cd6130416886b89b53108c05b91e29b1b14f43fd8851088211a401a804b0aca228645083ac888311047534d838a4a149c2c0857f1bf648dc7504d7f848638da220cec91b6e3ac423580770e561ce442e86b91ab23a846bb8dfb03ee013c1688e57088200cc6e24441873a03f407f84409aef00fc6b7c24b1abb01540364d498a4a149c70892371ddd2e3e29285231ab921464288b879b6e3c3a428c7fb017e012c7948851092a3adc2b184671b75217629284c090a300d424a8eb6909b011c1dc47fb8ff602fa27bc52309ee13f468647fb8096125c6d18d9900ee35fc019820b0f6e1dfc04f81891b19082e2b3820a81fb131c07e404b80961fe605f876f8a4a19a4260464d8a46149c8e445118c52360c8c643eb81de10d2025c04b1d7a0fac3268f23017e11fc78a862f1e0a148c29391c91dea131c288464d808a12341dc8daa8c5f1cf439585271ade10ca288c5230a4e33d420d8d0c87d7012c75e8d591dc635dc29281c10392148c29384bb091a11fc24a8f231e2a36a40d0818507d63bd42638b87077a2e3a1f5c5230a4e0fac2a1939e888320f43b743fd8a4a123425d411f88ce02fe29284ba80973cd40258467023d012e025803b1bbd02ee35c84c080973cd42b783ad102a21c402586290ca23cd402580bb022a10fc1d48697242202fc24e417da42e1a9a05fc6290ade0eb440a887110321e3c291918d0ca605dc1fe40bb9e6a012c31480bb0ade0eb440a88711b5205f434b8653017e3734791417d9e6a012c31480bb0ade0eb440a88710c9a02fc6d486dd1e46148c248850c817f131c37584411de9012e05d8f350ade0eb440a887110221f6c40c80bf1a92149428c85231e2a0e9c8e58e67009636dc6d4404b8c561e3c2b7839910ba03e4329865103b2057431782bb057213e4267835f0272213442887e90ff61e8c9af804b258102ee79a856f075a205443888190f1e20443ed8399017e352429285231b7a3c541d391cb1cce07ec31585111e4636dc6d4885d01f219440ec817d057202ec27f86528177149428c85230a4e34cc691813d0ff202ec42287988a233cd440a887110321e3c2b78ddd0dba11f42928523074e472c7338d550a2236a40bb885c9bbb3cd42928523074e472c7338dd38c56194a6e6c4912421371e09d81e50e92492c92a4dbd9e6a15bc6ddc3ad0c52228640a88711047149409043e58b4e20ec41e8823102a0f9400088a09b6f120c6aa4db380ae474208fc47b08de047c6d44dab8e661cac291870d0a19362e35c921088bf11fc291852508be48342a293aa9ae71ad49084d598a4a149c6a34b198aee4942583c5231ab12b6e0e081c90a46067c2874ad38aee2a5e24683b08b8711fc1d844a38b862062250c5230a4e02342de83f28883353479743fd8dba144a1fdc4a309420ff41fd91cc823f355478a40bf8a462a5c05f86dd0a2605dc28684670a4a1244246847d091e36a475e8f151e6a00e42b780fb0c52047c3c688910243396426040bf817e048454b87330e562c04247870c817f048454b8d730e661cac291850d15f2)))) (q (q (q (ReplayFast.packedGroup 6 0x496e187809ca47b086491bc325049944566bf91149b07360c80b51e38276478a90bc2bd240a48360e18306a41304e46de51e98b2e07ac71751db8e9e476a8f1c3bd0cee129a8edc1e526dd475e3a98530a3ab04e40a84e378e9a38da8e8c11505660b7a310c5970c41472e2cb8e2ea3930cbc73051bf883639a28d5c101029146666758e3b18d1461e20e8ccea2f719e418a86a69c5f1d4c71785309dc71d2c77151798eae4aba8bac10d03a9452633c813922f944a68bc8154a24f1d4c21392aea1ef1d4c95750efa696130a82ec483096940860b9816b08c540563a78fe582aa45e43514f37828e0c1279ac47f076518863a686209e6300740344f2f88521d3c795c1e90a623c9e8b380e09e4b0774791c36111453c6e019853f27bd3c5e01980010a7f1dec10341ab82ba4c3499641578e621ca429f415382ae06ac0a94f15835e063a788d2bf0d864dda785c49f09813c1626184c108fa12d277dc16b22b53be63a881391dc53bde1238ef584763f92778c7511dc53bae87b90ef0c0243b2774caab179e0c345da4ee383c64a9a76fc48d07653b6602984b49da301841164cd199a2106c6744ecd8cf245ec6ff4e878ea2078c7434c87827604e46434ecb8cf2303a75ed3210a613a7602f84b107993a6e2fb84329ccb078c20d8e649d33015402983069d2f1d3c74ac1e50a613a3609c92ae9d1312349564e29802638a2415d2cb10553a1e9af9393071139f639487370cce1ae273dc4ad03a939e695a853081431d3c0504e7783c6399273ac10903a939ae1de84a69cd307ac7324e67a46246e42234e658eae49e42234e6183e20e5a0bec1391a9102860be8530813b19e435340018142000404e4e5f85a2067a72ed2170a61396e0b383549cb30d54084915a9c771d3471d4e51880a10ca71dc6791c6f181c353888191322202718c0c7051d38be43288830c0d38ae14585f89c53006c0344e2783da067a712c0570795388e31580f90575048e091800d013d388607c84b89acf15b49f142b78c620ada423cd67108d1f2e1ce87ca9c3f4e449854e1da3de4e1270ac1e525c9384639893368f3b07943ce42cb8ab20b2a707c5631c55270e01989c2981f1d146074e0d84864ec2703c4f126ad380e0ef92c49c031d2498f4dff83c24b9a6fec75524f937ee21492b0920f077c48348a183d222826f9c033040d37be01b8206973f0ddc5cf4adf80622b7a3dfc035075915862b087be8a5b146c2964de58e9e18826f0c763072d087e0a1821e96871a545a1445b8d1a116a6efc35f26c527060ef92c6910b07d444244478eae111a4d4c0c9237d265e97580ad123d24fe0dc81c501e9247e4cb891f13520d6c49f491f86ba0d8448f4997932e27041af89229bbb0f541eb90149b9f005c00c92228fb315cc23b87d88a2311cc288425780ea16a412b4dcd89a60fc26e5c05723f936de2838db69b7b19e41774dbb8a5e4c841ff4db7889a05a42734db386224d526d5c05f079136762c283ca9b33016c0ea4d979b2e29bc20f8cf69b2f10a420d8a669b1b3634214842714e13636537842b1a25087e10f83049b1707b406281d49b070f4c1eb90209aff35fc1e983d1227535fe89483d7224d35be2c082149a9f149c06481d49a93078c0a84b8f83fa0e8c2c691c2968712049ad490789e64952482c905120e157242ac1dd03ce078c506483b90aa20ea457c5ef0ab9228615080b5085a4aa48ed485d8eae22ba3fdc6390ce51fe604584db07e11eae39487310e151ce629193108dcb077c0c7459383ba4b3229dc74f26a50fde1fb8cf88a2300dc28844b98c560ae20e7c037230e081a05ec52707d502ee05d85331b8a159c0e780bd023e00dc10387b70f1a00dc6b38eb101f6148c742812302ee061c75b848f0a1d073e05d85331afe371205dc3d3017502f62928d99088102ee6ac8e891ab2372c05e8ed10a4e02ec1f58d4e817b35646e58d591d1210640e785410176353c01e882122d63a8205dcd590176073c2a68567073202f401b89c308ce355c3fc84710a663a8205ec5250a4603dc07d84650ff102ee0e7854f1a9202f46ac80ba817b149429186290c561fe48e584b88177372c0fa8dff00aa35242b181cf0aa2153c2a6854b017602f429d8399088235bc6a7803f171e36343fc8ecd073e1eac2d58e1d010600b40828d83097114ee6e58d490ac6045401b853b1b2e1a7c122820705ba1ed46a8887103a61fe229dcdcb1a9200dc6ff85631c76090c10387b510e2164c42e8ea10d2e11ec32840bd9bfe158c3d7888b017a00dc10382451b2e164c750847b0917167432840bd91161ebc6ff8563039e15042208d6f007e081c01d8ea10b26365c34f80bd0ca1073e6d98dcb039e12e43728d97048a159c0fa8d510ff20e7c6d980bb0916387429d8ea10e72353c3268ecd0b5636746a48629277d1ce66d9853b1d42073c25c86e51b2e09142b38d510ff200cc10387b510e236746c58d4908ce1a7c5a1453b839e12e43728d97048a159c6a887f90076081c3db88170a76353c8f483988a7700ec2b381cf097235443fc8db31bfe015441083ad01de11c499288a08917073c25c8db31bfe01540fe848b073211046a7803f020a020c01683a11d424b5c410448b9b66128476681cf09721b946cb82450ace35443fc8037040e1edc40b848b23d23a82245c1cf0972) (ReplayFast.packedGroup 6 0x934a4085f301920834a1e82b305820af460a81b901e63384457857505c20454135824f27aa10441e6929928ea32cc92a886310be21843c987cd0f36054c0a786e503660dfc1438c22982b032439491c9189a03d420c91d710be1fc4665829f18aa377c60a542786120c94a139127027231b2a35c7530b5a04cca03841923ae4abc43183090f2609340a7946b05f604542ed857505b9525e3a9947d0b5a1cfc39e80ed01de039c670929b0202525416c82df061215d497185db0cde310aa4ac73f0e7a04248ba549384c2023a913c73f0e7a5194a4692269df705bc77d4e5984c23962a48c7550711523e181824b060d52360449464a2ff1d34099933f1de22dbc2cb81d922fe055466e8797028e227404e8c68a51b4a341435483a90609d21c0c7230e7e1cf42ee841901e607540a38381159e33a4610944f193633c466f851b0a620dcc361867723f5522e9848802a913346c66492831701521e7788cc8a90b17e42c3824c9cf339e41ed548381de338469fc0e701da029469f54818e6e0c0ca1e824ca8ff0804086915aa8fb281c4de829f12d551de2a885570bf134fe1368d3f03fe456a73ac751071133861d18ce09a7f1cfc398873d04da39d4a324cb796de32641af8cec972733ac69f8cb7172651dc3a588aca8f351e45c2947b86ba2d6aa3cd28306b632aaa3bd3291a7d51d69948d1ca8e71c24287848905bd51c639887290a0a51be337870ea56f165c3a692b685d704e4175546d853e30ca648cced053e313a5aacc6b19222d549418c8a99c30e946708c8f81921042567c74f0ea233a2391c72316422b3c1878aec8e47323c391546b80ba50f2a34c42728d1509e14f928318a90e0e0f581df03ca2a421c0c38107052c8e10f936a87070e0c18d945d16222c8c56e851b0a6219dca135469998e0a7c61754658b6e099aa27cce903ca2bb21e3c585078d2c86a328b2099b31504a274487890e118a558cac7053e2ac2621ccd9053e310aa33ccf116e20d7c64d4b4996922dcaa32caef053e2b02a2fd45f15c52a6e0ee81e315360a7c545546384da0d2c16f538b8e6e4e2aa30cafd28bf0a7c55b545d96365174575538b896a4e2c1d388aea8bb0a7c55e545b8cba41ca165c21f0595516618d89daa8af1304a2ac737096a4e2c1d39222a8a72bac0ec8b6ea8a32cf49508b68a30f130c260873727164d9c25a847f0af6488a668c1ff04dd2e5e6689187084232fa5a4cb49053e2e5aa25d44b1721466667485972331513e2a185f8a89b0a7c603544b853e2d12659c15d02b632caa24c4eb2889500e27c8d0c99c3153ca01461199c2334c3088c6ca87b1cfc398873d0e5250f2a23c5b507dd313669d8ceb053e3132a22c5130939510e39f873d2883020403f81d4a87f16745e7543da41608c2a1dc457096950e615e9205286f070c181505da0ba13029b3d36709810b360158029059a488a5c4cb8917362d5c5c9813908364d5aa1accc7083632faa19c023026150c69da82dea85f0c6c94154078376501aa06c31b281950b618d940aa85704cc183542989e605745685427a72a217a8e2c4ff238a380a781cf030d4d509627c8cc4a8471b0c3608c9925e63392a10c8830832181aa0fc521272950769a384c2a7174e2c25a541b80da00f407a5419a6a231aa74dc5ed1d35396e1628e5aa82f14140ba54158e6e087c8ca81471b3a4ed425a541388360ef429893212541504600f83caa22b030420d86109aff35fc88a540f83d2108c298540d827643a278ac1d91e2a0e22a05c11b03c60d8428088a31e2b201c40587930f3e3c52a04c1390cf24c3293ec66f24f94bce16292f282870c0c18081430459501e0e580f4a80b04cc25a54038aaa17e2a00c1e5181d4ffe08d930c9c031b0c70053fd82ce4fee15e8354a7f307f410083009e2b3c540a853f78e621ca438653f5879614da9f9c3291cc122be2f988aea7e30b141aa53ef883e18429f6c4fd023614ac9f1d249029d4f8639f873d020204c29e8c16724094f062cb925a88a7114c27153bf808604c29c9c7290e6e0ccc9c953b584020e9c321855ca60b0ca49828219111d4ec61978390a7570b0418153a3807a01b29c9c6590d71492e0f2811b24962a8a9c5c44f09851aa60ff81fd1c611a9635487170d49306e60d8c24a70b4bf430d47cb8f960a1a67dc41b19f54dde27581c3096936ce09c8db2a6e70304308c13d0c211e863d0818e9837308c3258c1aa6df106c5795363841a09321a2c6c306894be697c938ca6b7106c5ea4e77863639da308c3bd0d0618429a5c4c12696130a9acc13926af1d249575337827243a61b08ef0a1cb43b487483d321c9443e23f84b49aff35fc89183d5221d41c699b9070a697113429b5071a05e08d48385337848608f47f1532d80aa01a298fc1e5181e192c38e8e009cfb0ccc73e5311864a4b5a986cf030d454c2e3619308a5fb17ac21a52e58e9e14c296bc2bd23294b360a38306a59713ac23e85168df707643a284ff25f21bea963c4271c7520fe09c883ea44b489429752c5843209328e2d1c524a94b0643f86fa9c77165c71d52b78c0e220435452b580ae1042958c3d12039472e21391ca8c2318441ff4e7582d639d41aa4c8f86360c3464752a99b0640ba953c2b3240946968d28154a50713fc1b08e66a4fb142c387526f864a0b82717c1e51c5d)) (q (ReplayFast.packedGroup 6 0x446a9408f859a023c26080ad12fe018c2f58d9d0d8e23cca0394548d8f02b43634a8d824a067a4ffc9cf083627124cbd2a90ae208124bfc1ff04d523de398873726ed1e660608286859b023c16685eb0bce17a44bf808f059a17ac2f385e911ee023c30985470f3125fe47988f789820c94a0a48f38baa186a3fbca91061e2a323cccd3f04e90b361668afb011e0b34031943d0bd63674032936f0f32186c2eb85d526921fdca0388f28fef13042ea85d70bce17ac3988269238223cc0e192990fee144c88348f389861cdca2b905d11e51fde2f385eb2382029439883572532265c289817f20fe41bc13c88e88f3303bc363c61304e90b3639491c900c650f4363808f0f32175430985d700c617ac6ce8065059a25fca0388f70982515c01287f692ff023c3cc85d700c6019416685d50bd602946ce88f709821fde3fb8935126e05fa3fbc5eb0fee51540bf8133136e43a450247f7936a280c1b087f691ef17ac47b890da86a33ec20d928316ed23de3a78737267e385426084c302660454a2a88f3a6ce080416f42cd8baa184c2eb85eb1b3a2e244ed82cd280e3454479802528ad0b360ec85d50bae17ac6ce80a504d223cc04885d50bae16fc4ff8b93059a4a6a479c4c102fe26f49418a0a903f1d1467647f79de204e44c48e6512fd1e661ed808e8d8f0c2412643db84ea0e06077861a82ff458ca2a408fa90616b41ed879907b605fc39487f7247e2c8405681ed29060194031873f0e621cdc06491f3011e0c24630945f121e059491b93fd26d6069440f87090701023e0bf87290fee48fc59080ad28ba1d3c28d80c923e6100c20c83db03da019439f87310bba23cc4868abf121e2bb41b9816503d6353c2988133028e4584431885f1622023c4228677094a39643d6843f15ba13ac3638b1491e71fdc06491f308321ca491f817f28ba0f6c59081ed290616fc39f85dd0b2e47a471b88f711e619dc0b28ae7028e353a54dc50b09850f6e1ed87f782fe520c2df87290bba1fdc9f9945d16420e0c8e58afc8fef05fc57e817f290616fc39485dd0fee3984a2e949716411fde0bf94830b7e1ca42ee83092392517459092c715610abe02782ae8f330c94a42417f82fe02b40f694830b5a1cfc398826b0f324ff41929227291a5194a42824d22ae4d1c5b7479982fe0f6e056827d84d607b40318731287a0934303948d283905fe39491c9189a0f6ca4185ad00ca018c39b817f18c2521412685f3287a1fdc13e85d9287209aca3280271886157213ecacf0b7e1cdc13e831b16e226ec6788ce9289e4dac60a8c9b28ce308a13ec737291227f46748b911a7a4dac54d8361114630547788803196a06cc0d781b5261505fe62683db0bba0c24192817f04fa27ec4fe8ce91722322c54d813902aa521c3c8835b0fce32d49048efb254d09f6a4185dd07b63134184832502fe2b3c13e8cc91702329c63b835b1df109f62ec827d04d62d240ff86e1083210cc20292af2716321a370c26b19c224fc8bf920484fb1cc405280ef04d233848fb947f06a505fe5678b55027205fc6748b9121d234f20bfc1390cf20dc428d81e526aa40543c887930fce1eb4431935f24aa1b846788b9918a63bc413e817f0f3131361ed8d18984713fc97c4c15857a0d9a5a4c133280e106495743dba90616b4031873f0e620f6c0f680ad04d62d24a42824d287a4ff4a469465268e06945b7c81f0e124f925a4c3db015a09ac0f687292392520c2df87310bba0c241928607244e04cca03841916924cfc8cc4b49a1ee3132303c1671cbe0d521edc7292392520c2d685bf00c6177439b8b4907b617643038c61290a0934a1e94390fee32cc13547f780ca1cdc05280ef19c22c8a303c309064a525ca34919887b71ca48e48b490e9a520c2d685bf00ca018c2ee8c1518465214126943d07b60c6c3fb81d70376520415982bd239632445b78c990b2e51a430347f7849a50f463085ad0e7e1cdc2ed85470aea207c9b546079bbe181c44187f6903f09ac16d808905f6353a1edc0632906308c126943d0b5a5214630872923922d2439b907d037603cc9d58ce1115e15d493784c30e6e045482e815307761e5440f859728d20f6a83ec0632906308c126943d0b5a52146308c151692019406b82330e7e1cdc2ed855f0a8e4dac26081471a9e02242cb8f6520fa3c6c8054c238e5247245a4874d290616fc03280630bba0c2419294971922165c61181d7266e45246345337853e512c99b8c02a333466471d946aa2ff080413082c322b5308e2ee85bf0612165c60a8c230e9a45fc08a82d102a651f43ca9421127d45fe2ee85bf06123054611917f038a03ac06180c919c251dc9b4944d28f9525e1c191caa8fb1cc41358355244d5136161946504d545fe2ee85bf0612308c39f873d03aa45fca26546b853e300aa26c5ad05be509e2ba85daa2ff09ac1a5922698471d34099940708324abc8bf8c9123320d84a254c158b5a1cfc39e80ed01de039c2ed8ce10a9215d494d8101292a0b7a5a4c7292392520c2d680630e6e31345a4947d0706525c60a85d904d6308ca42824d287a50e4659d465004e22bc621c65d05820b6a611c7530e621ca4184832525c6310c337870f09da4954431879326aa04e4a268c6c982b018ca418729239231345a494970ea60e0ca3e85ad0e621774a359427290a) (ReplayFast.packedGroup 6 0x179c3988a2b04ea09ac2ea81ff16420c243e9881f190e314c2ae867925e60b141aa815915ba26fc1b887310bba078409c8c1d183e339466794230a3a084a4dfcced053a313a3e9c74f070630143e993490a5e21ac40689bf15c51f4e9a8872318c60a749418b388e4731bc14e8c088973231c22385eb011e177439b8a110972297c50d8a3f150628a452a8a7710aa0c6c5118c9102b61b0c29080c111460c94a4544b99422231c22385eb011e1cdc3a78383097228545068a0f1426288450c8a2301821b0c0ad84ff0a361c8c94144b98e9e17ec1198a75196a292c5128a390562296c5288a8509fe0dcc3e980c102b61b0c42f8ad10fb648643f88cb3026a12e46ef4a4b8636298a508c8c7011e28ac5088a8114be292c50d8a8314520d8464c4a8194b229d4531d283144d28ae1928b6e918f18445314723a4aa0c24508930910bd111e0bf808f0e5228ac91f8a43143a2c542238a7d0e5248fc5408729247e231c13a826b03fe31ac9a88a1e8d3704ec8949352888f1ca4515923f162a023c0bf8a43143a29f46698c3b03c21cc42ee827504d616fc391948d27aa111c18d8c9b0d3613b427884e919cd1a6e361874f0a36495442f8861272a21fc34d86f2888f28ac0bf808f0e5248fc53e8a43143a2c543a78447034e04545408e14888f023c3948a2b247e05fc5218a1d162a078453e8cd318761c8c135948d27aa111c50f8275182a05fc13a857524de1b8e24884c2888f1d3c39885dd1d96111c92a84ed09e2069c274812d1a59111e33c83710e9e146c431885f10d622643d69395101a1a8c64d86e3088d1c8e515808f0e5248fc50e8a43162a0784398816727fa0d5450f8723056604e4995920899a707842ee82750b7e472a635c73f0e621cf4394832518862e449059236962b023c5158729247e4e6a543c12d034d295e2a28c1494571ca49d88a2a947b178c5424a2b98d605fc04788c714ae023c50e8a2b18d6023c521817f277a30ec51e8cc88e33140438c4a858e8a467a51ec32516de0784463873706360a745a38c13285a0d8462088a310061fc46ef8cd3056604548ca8303147a04cc28f814c9457023c4638c6b02fe28ac52bc737064a09d413593f916de16b42ec82670026008c5434a2b811e28746358a45011e311c5218b15064a2dbc65a8a8514c228ac5208a570636228c999815b0d860dbc2ee87371bbe4afc159827b232a0c0c51e81330a3e19dc8e64a85811e2a12669c737064a4fe46ef92bf0566093c18082dd04de0884338865f0b5a157265aca23144a0d7c5284cb38fce1fc49af8279257d326609c83151de131ae39493b116420c240478a4314fa28741c18a1f0e9e4d448a48605150229c251bc65d05bd287e50f8a3695871cc4394865d0e1e1cdc97982c528e61912532cac3053a2bc20bfc08f02fe31ac2ea85eb0bd22992648c81f14be29dc5418a4b14aa078c290867906ba4e544018e74990f23544b3829d136d31ae047938502fd207e3a8881e98ab02dc05a8c3698a731a414e8c0298a300f40584c4da84a333260ec29d185d288e1ae8361144505fe60e8729011e05fc91f8a7c989300745234a85950a28ea543c325246e08842ae82c1150d311e0f181d9144930ee5a4829d18a530760478d94982b16b42ed4c0783d24b92602c423184e0a7465f4a8785b20b6c32f813082ff05fc2f585e9011e10d44798a65948e389400f805328ad293e1278286948b2914532417f82fe1ca49d8417f82fe023c5438a4f18c228740f288c701221cfc39e8737164200f459180a7010201fc54081f325ca0754432813322ca4cfc070831b016a30625c8c5ad164b17642ae4b21849a2c4602a943c950f023c50e817f01220c245438a4e958321fc3794a1f96420aa458849bda92a00b24b5c24d007a4cb2308cbfd199505fe0478729276205fc5608a1e82ff023c39493b1148617ac2f480910e6e0794531896b137a4c745c48b910e9205fc126803d00aa08c45918b25014e4ca45c9417f94c60c9460280af014e1ca49d889bd12d6023c52185eb0bd2177421a861111e638940bf4c058e524ec40478a43137a25ac5c48b910e9217ac98e81e501224ca45c98b25964a2ff614e8c3297273c9c2974b9198aa0a746794b898e62516c2eb815724452dc6088846296432c8463546df8f5a1b7c3504b6f8e621cdc5aac2bd286e0d525a4ccf105423092531c08f14e5293e047939a949b10b46644a47807a01a251bca47146e2932508ca4f14220c6c18a8a46949f298c50f830d149d2c861508bfc937f0a740f38e7515160d8456149bd937e0a744b64611a63a26f414e8611083e334a4ded31d180e30ec9f78c4892d726f414e896a962b1d443a68a6082071cfc398873d0e521cdc136870d03fe197445785b702052c4614e8c04946f0a7c51b4abf8e8a33c2543c74f085237ec0d98f2a950310b452ecc31053a3322522ca45053e2a1a51eca8114ba28f2542c29f14b129f65428a7c95032a04150829d19bd2a1654282a9157d2a0660e82a9188d29f65888a8094bb297414f8a7c95bb2bac14e8abc95832bbc14e8ac0950b33a414e8c4a94872a145218cef053a3142521ca43240d2a1656e8a84943b287473f8a15053e283a55fc2a1183d28765768a1d053a2afa588ca3f053e297a56eca4314c52ac600b802501611b1e3028de4859b))) (q (q (ReplayFast.packedGroup 6 0x3d0c7b881851ff10e4e0f88392980707fc1364bc18ade40e25d3caa717be0c6c5e241038b0e09b41459233020525d6170897505b52e6e43887c6972b0b8417982de8fa71aa43e9422d8b0e08b2141c48305052e4e8d885710ae642c25bac5d902ad2db690f847308f642aa5b2c6290ca52d8680c8f7308e6407a5acc5990e452d2623e8b4892b733a414d8c1e92a32f041ad8b3492932fc414f8ba69287250c4a489bb0536256a4a4c2a5052e25a24a1c95112860a7c4a44b578cde37aa5a4c337168b14dc2604b3997ba2c8614b8c30963b42bc7028ffa963700a4100813105bd2c56384850f162a13ac0989430962b1c2428784eb020e044416f4aef896a12ea576c7310e521c340ab865d24452b764e6842713a52ae62f791bd191d2ace2138bdc94a316742cd8d18937b08044de445f8c862dc2047c45f011e0f6a22fc08f14a21aa43e985f10bee09d48e080ad0e621ca438686650cde0e8c1d3845f0e212a7625d943b0a1d0fde2ff83f68af719b42bd4a998e7e1cf439b84bb0a1e135c73d88f694a3023ca41460994a2182485783d1216d294685490b307a643124acc95914a12a2e18d8afa950733242138cc69503077c9554a77970210745bb4a6589e633f226bc1c30976143c26b84b494c7130c88784c094b743941eb83d521c5239e08d81d9062a50223fbc7f711cd29563a981e524d529461c1945294971cfc39e8147248a14da391c7510e460e323fbc31b0fed221e8eb8597110d28ae2cb860e94473f1c2378fb28dcb057427986e4903f1d541c6408f811e28ac13586a90bea09742f685f700ca018c40f83a71c4a1cdc5118433280e3b3a51fc30f06362b2222fc45f097928f633282e094731d543064a2b811e1ca439882691c62092c51184c30cde28a66bc870e811f175c0474a118e621ca493e46e1a3163e5a304c3d507ae429a047ca23011d09f60f1814e811f023c0568a1104f9023e511808e88bf23dc287408f88be106439491c90b7e177404780ef086628443708608942309ac4bf8a2b18d6009ca3246e192b216fc2ee8b21061228443708757144b49e48db46e1944a280471d898a88bf16b422f91f3015a030c13586e104cd117e398872908be0ccc332806505c20b6c387849112eb0414098445f99c225d422f808f0e5247242df85dd0c1125d639b832527f231aa22fc08f19c21ca48e4845f16423184635445f92b216fc2ee8309064a284451485dd061246dc4ba845f0cde130a514ca250eaa0e34404888322a21832508c30912b216fc2ee85f3142246dc4ba91cb0bba16fc18491b712ea117c32e89d3172128464ac85dd144a1d541c6880912ea220c2cb8a10944b34ec6458b1b159e04e497f445f86122564398872908be13b4387445f8ea2117a511c7290e6e0ccc4e046098c122bbc6778ceb03ca109c510c75324d5182630483831442288c2138cc894471d3c93594188c132bac634831519d231a43a685970c1128868e58aec910307649774609813a22043044a1983d6284e3ab927a94231d543044a0f8e521cdc4e0c6650d710d2638e8348937f0c949fc8d7c92f30c949fc81471e6e4eac58e49759012220c68a87571a32109c30649598706078c0ee8a9892af255c1ae836116c1255e65c835b1729114626184510981249612d8d2891eb1b0c0ad86f891e3096c16290308f431b040ae84f9099d1be63d086f891cf2d5c1868a9c91cb525416748c784b609b240fc7310e6e00b45c8865d058e0b7c08386448fa71cc4394870d02ae19748f74583938245dc95f42af8b060aba308c61106ba0d845b2461197360d6c65e44b98c2229ca223c4190c3505fe61d82a91691054e3948153088e1f4c2ea881f247e05fc04789b10971207e0a984470fa6175440f829d02fe023c4af84b992fe17a42f387310972157240fc153088e1f4c2ea817f011e25fc40f88cd2445207e39884b99cb612e23e9c17f04e9054e0bf8153088e175c13a472380f21a9225cc26b1c525192211cccd053a30d20a9c729276212e40a98add0972054c4df84470bd6231c047817f0fa61cdc66381e118aa0db418d829d168a304461b836102b61b0c29088a31016200c0db813918060c949844153811e05fc22388c709721f4c2f585fb0e9e0e0c0a98a650e460a745728a9115aa23d4478842325911c8e54588e511ce2acc55c84ff0bc6108c29741538706231c3a7851b011e05fc22384b90fa617ac2f485e70bf6177440f872312ae02d40a98309062a249491b8c05041a25649728b5910be4e543e688290cee0a1ca288b6d049e0eec8ca826f0a6e17549da4959816a2a1442f87cd050e093c1354925969e25645424153888e17ec1c189570bd617a42f3817f0bba1cdc4ba832527f248dc602820d267e04cc9d58153124a15742ea919d230d054e05a874f150a13fc431885f0f261f341438b9302a6093c0c1826f0b7e308c649497586e61d3c28d897516b22d3c5b486c30cf247eca074975950a217c4ac8cb3192a108c9a8495992f225d42f18c5692af2cf44ab8959147a302a391c51b0bd617a42f385dd0e6e335464f8b75184a02dc211940f06de056c3ce885f19c61f34414877707fe04cc09c83bb0e4612d419291951e6e4ed410685d52519207e18d829d141e4a0c59d8b4106ba207a507cb4b182e30f41ad881f884639da3e9c5eb0bd2) (ReplayFast.packedGroup 6 0x1e123b5c7ef23061daa3c2c78501c935f6154881e9af71d5c6fd4d798ec239826b9c1e102a9354e934881e9a830cc41c84d3f8bae49025d4c7590e152b0e18d91b6804b00941f848539062214a550c09100f528b65168ba9146a0a745e7423f95422b0c122823f1fb128be2c48740945b28bc154829f145928be5d082a1145d34f662f82950bee0f1a696d391005a48d402a829499f308d4120905899e3005c00f806a94571d345154c5598aa3f0a22ec63708b933be2f087ac99db165c3534ceb8aa2504223bc477215a435423d8f9899d30b8416c8639059d339e035805100ae1052550d09515423faa670d0ad219611c47cc4cdf837a07140568e27151a04a49b44047808e0eca669c50b0e2532f639887250c31221e3a68427110d32e69f5826c996f19943894cb38ea232960f58a248c3b1cc4392861c817702ec0254c9f8ebe187a64dc5a7276d2c9e5938b35053e2cb2595c35d165532563f28e270a2d31ae0c281891f19319e2bb85da98ab3ebc1e98fb898973fec7fa83d51fe1311e04693d526ca00b25b4cb69192a0d7c66a4bbb965a2f4c1af8bba97330d745cc495792ae32da4adc28b045925264ad894897a3434485a83d32159296e8728a5b21ce0f448754bab97560a7c5e845118ae21442604c5691af52ef61308c54974f16dc6354b9183c2311a567c74d159d1d763ae93b096e31a3c9d54b6d862a48225b0c5e525412d262b68df296431b4c72d456b8d2a3cda22dc58d1da105060a0845a87f714841fd41fb83f615aa507d09521160f4c8464157811e283c0ab4b1b80ae3b620abc08f02ad2b4e45b83129587413411b8ffa916f22dc182803d280d10162028d9c82af2d5c0ab84c2954308e48214a2983063c5a3e9c2a5053e2e8a081cba70fa6040c66547d386320c74571427383ca4f8a0abc7310e5228a2081c31715fd023e081808f0bda08b4975873704e619b40ab4321802a007403642738e621ca438685d70205055e32e86651b9e2dc48fc833682071cc439483210e1a0b4c332815723be023c39b9341066e3a640368103003202ac90b87d328ca09ca54ec0411dbd1f060778274849309243e08806942328445974a999992329c1ad8b8094232ef41ad8bc4936f41c46044997932e454420d8cf891e323c48f74943802e007c036465580ae3672327c25d04d50c865ab83208bf3449c8bc8bce89af2d847c24321811e1cc4394870f15a62a74116934109ae16b4184873723be17643278a110922256416f820105660c844a1826b04ce485c5618337115e12dc2198aa086431cc4394870f0c9e124416f820123be28444ac85d915a62a74276808f2682135c2d685bf061217741908419086626dc13588af1586099a190c08f061216fc39887290e1e13b48ef864f0b5a4d04a3883f109220b7c23385d915a62a7411686dd0bba338454c85f90b0a35fc5a4869716360c849548b6d0ae219540b04b1b950618bc4cb4a998402023c2f98c8f115e126416084b7066d193e04787310e521c3c5698a9d2682135c2d6864f03da181c133826a932f4544689464f89860c9c34b85d923be023c39887290e1e2b4c54e822d2682135c2d683090dba256458d8a9919c2312c135893f04ce481456182b3172222bc2c28d7f084241c49548a551472265c2b881390f6a055443887910c9e1f9c31282ee88432a0ca348b2108412a6607580f31ca210cc2018a9898972c6c047934119c209ac2d682670c122b0c2c28b9096c32d841eb8c4b18cd324601f93e0962b0f441eb9102953b17d42fb8e250fea1cc4394870f09da023c9a084d706121b7439b8433113e4a2c354826b127e501c304828b04b63c1434b8a9d08ce35fc58a8c91255241c42b88e388cab4e8432a4c91950629dc8a8835b194d2c5658a92a91c0a43ea58aca8322a2399c6894a9d8bb216b43988737153a2c5400c8b90870b05549348384991716142038e24845b01541164c878e621cdc25a81c309cd319e8a184711fa931560b78356989711bc23d8c5504723f225b0cf8516c2312c11c911922453156237847b1eed0266006809898973dcc7c182391f692db680b905b0472444a370cb6d0dc2487a525ca4b214110862108d7288ef11dc7cf84751f1d11de23c8477216131066608297054a3102604cff5218a08e48254a4b9fda08e482244d7811e00f4036805300ae0154076873f0e7a473c8ef80ef01ce0c2439887290e6e2d5c5258327015a09a43878c091dbe256426b92470a0a0acc25b8ab90c122a86550895b20e22a0ca34841b052e30e2550ca55147204e40aa87910fce4c545f5912717d9292e39b8337242e2a8439f87310e7a1ca40ea9443060e0434160870f1496065ca0b4c098e621ca416f870f032612449f04baf86b632925ced21704cd2dc662a83368457161c1154aa584b60d5a4ddc13b18cd256e4ad8297054a312a4dbc9bb136e22244fe49bb8c5e28844dd4a4b866e1cdc6438c8b097a292c5b84aa18cde0b4c643494992922f3252acaab154a0a7c5504a39975e2e7414f8bb49113302440f432194aa2f345f88aa914721d540f183211111295642e8aa514aa2f3a645c3370a6e12f2643c337259a12f2635c5871c553156169830698a72a9c5e2830d176130ee08d8f1488432f6c2108bd4986f302493b4c1783c63502604d26d14712c6e00b8b1a980b)) (q (ReplayFast.packedGroup 6 0x106403581211062146c023840f0746140e4e68852808f01ac09088310dba0034023851d0e6217ac281844d09c63bcc789848d0f123aec60a83e51e59215e22b88ae90a7103c8b884a9078207141f484ea8da323dc20743e98da21b542ae41b58bd645c20d6d46d1a3104864188121074a003403580470a42147428d8f21036a3aec23a89cd1a1a33dc67f83e707d212dc226849d15f6345408a803f106606b41e8916317b60c547708c75095e26fa0dac06b273d06b639081ad036a1c6c781483d9dc20f4475d483b81921052419c31d0f7920c628f851b1a1120be04583f08f7b1c840d681b50e3645f2324c737080e12d2090c099008e048423387bd0f1220f440a8491001a19248c78da68f7b134c0068f128243011c006864909a6048428146f9819247ca324c00d00d62a5c75d4603802e00a409845c1802650ca281c51b19fd0f86290851b19ed04862378f128133147428d8d0c801b04842e08603008e02641eb851d0a3e00346b083e11d4a19244178833106e21c42818eaf0c521e242258c0908ce11cc07b93bf1b21140e25485028c9317fc290851b085e035c2b0c057148d0f861f0881b10ee1582006c1210b82180c023809907ae370c1eb86491b2212440068df51d5d192632480570bfe148428d88850f6e20d4754842e8c930f5c2ff85210a3600fc6c888850f6e20d4776842e824304842e0c6490132011c2b185c10df211fc7868da11bb11be6324806b0761170603593b3008e158c04c85ff0dd61ef442b885910f622442e0853d0ca51926301804701320f5c28f851b1d6a20ec757860589523422301c603008e02641eb806b07aa3a7c76d883b1ada0ec2301c3d700d60f5454b8e9e8a07147428f84d31a0d122e08d86f8875f16c42ae412180d62a5a04cc06b008e147428f83d707aa4e7c7608e9f00ae04846e18df51d5e18a41d7846b08e63ad46c88dcb007e01a406b848b026205dc0ce8d61006620c43d787b7106e1dfc04c844a891708cc31485630a3a147c07b844b27d22102090c3d707aa01ac9cf8e9f008e119c2458eaf08fa120c34e84a91d6a36442c68df900d6011c28e851b1b8600dc11c82090f72216c43a88930242140c2be854b0ac61b7432485db0bf6167a090c5630241122e2338dc3075f1e2441b888b10821ee431485630916364478a8dca80d7011c2a086050aee01ac7968de307aa3b9c34e804100ae3c6497b8467092a1e246d6806d108200dc11993d280d701ac1d78f13111a20ec76f8f20875f11fc97b406b8bfe0f542af85410c06214c6e492f7075e01ac6b6c47f1da901ae2338057093211fc6b680331dbe01ac6ba88570f7937266e4869d1ba935d62548f0c90a7157c44683b310a635d2301c3d50abe01149568d750c06214e76f8da08c074ab423f8467008a3b7c7868ed500ae1ef442986029b43119c3148789108220dc3dc888b1076122c24a8da0891700dc2454d759dbe11fc6ec883b1ba920e600e81309063213c71a46058c0a011a3dec51d0a361ef23c4c51d0a3e18a422146058a92151c2af85410a3a146428f860507ae0f446a58ee11c4a3a7402b849909523c4c2378629088620f440a878901920eb48c7802f006a369c6ba8e431bcd1e26034802f075918162a0851d0a3e3aec1ea8e9f00ae12642548eaf0c5218140378069046600bc01f8d911b8611cc2218e0b0411181675d83d51d3e18146b08541093212a475786291c4a015c74e80c90f1238d441888410f72213c6e148318a3a147c225844301ee03ec23393451b21122e24582088f1318a46a285490a8e147428c851f02ee07b40ea92e9005e00fc6c8847308861e248c646058a82126471280571a8a15242a38605148e032405181ed015118162a0849909523abc31485210a3a147c28d8e831d6a11ac22188391062365406b8e350c0a10ba741c03d0a82389402b8e9d1a8a15242a385430a3a146428d84191d06365406480ed1e3a45c471a94410bd61814016816d1a6d3c760768d4e9d0700f48de8409010a136c0ea80ed016130260ce8d9118123a0a776c0df1c6920ee28e851f0c5211ac776883b08853c5611982049ddb147428d86eb08d6140a763c0850059003601f86290a3a147c01992530f5e1edc41b877f0886112c233800d01ee465c04f4e43a88203b45234603807a01a4290851b01ae10bc3018e429bcf00b407681009b6301fc042917087c3148428e85a707c111161228dee808f011c78a8ec6808f011c6d880411cb63ce48b585410abe3ccc6f383d50bfe00dc7768057093212a478e8445107a01aa222c4451e4f119c1d9406b8a42146c3da8833040e10bc11980d700d5111628e851f01f61112023cf151d8e3c9c0234f2b820e00b2793cf15092a3b1a426c49510993c561eb8f32857318c415c44a7a3ae4bc42534ed98cae19844574ed18b9e4a7273dc5ed193d226e046889a80c3018473d4ecb8d121ae273fd14b046139ee2c683ca9ccb15c49d2463b8c7e18ec3a04e5f8d1a1d0431f84b49cb715dc8b54e59890a4a1a728c1d903b6285a319c6350c661d0271dc24b00dd38e6092812924690a1606082848dcb0d843724e378bae186a512c75503d6109c5124e2b8d0e1a142ae4d73871a06cc40387931ae537ce2eb938e9bd71c34592c5d1164937963b0833123b9373e3af92390d0a195c35c478583ce) (q (ReplayFast.packedGroup 6 0x38cc10188311c2e002c75f83770e7e1cb41bd8eb90c321804609833b1d01088e101800b10a1080e6e08e330406357c155837b06ee4f54751800b1d7e169c1118252855738cc05c82351b81094e2b693c51691080e0058ebf06f60ddc9ea8ea30b4e02447408dc100f6080c71980b9046a002c75f856d040a1ecc43c837706ea359c2e4829f0de23acc0ce8b6704230d7c64942039c6602e46e082351d02002c75f856d040a1ecc43c837b06ee4f5475185a71bee1722005ce811c660ddc1bd800b106216cc13482671abe094c6e08033106202e411a82030f5e1edc3dc878d0efe0aac72a821105ca05dc0c48eb30fb60dec1bb93d51d460e742e082d709123b1475685710c5603fc08e82b885cb3704019837b06ee20c49ea8ea300ee0b9404b421186f60ddc41893d51d4601dc1ce80b903ee06fc1bc83751b1e48840c180f9012e1d9c14e8211169d0aae1bb837927920b4c1688ead1d8a2b7c6c7425386ee0dec719800b106216cc133802304d2357c1bc8ce91c6602e46e082350066080c3db877f06ee0dec41893d51d4601dc04d8e3306ee0dec41885b304ce006c769400b9c6602e46e082351d020ddc1bd837504a6385c9ea85b304d23a8c1338d5f00ee006c01987dd001639bc1bf8c0b04063b4c15547dd806602e411a8377037e0dec1ba8d8f2442060c1018b3d16760d741558b4b0552175c5a3400b85a239546af80331c6602e411a82030f5e1eec3ed87dd00160b5c3158ec48fbb02e411a803304060aac172c0d71c510aae3d987d50f6e1dfc155835b012d002e05c82bb001635bc75c42539c6602e46e0823506ee0de41bd824f04d60244024807b1caa0cec5fd82e51cde0b5c76285710c5608143d787c30fb61f741294831817209e470b482183c6079c50d48178bca4dca3efc30b041e410a3decc6b1e76061c7a743eb96f2341427f8cfe823f047c6ed41f983f201d43b3411f823e356476e411f8096047c29383d508663c0208fc11f07d63adc02287bc87d7047c29383eb1041047e41888171d6e047c2b893a71e51047e6b88399023e1f7c4e18e92902f35c40198573040e1edc40b87bf08ce215c7948d571e1e11c41cc485788f611bc5c38da290432084025485388de1efc8308b64907b15c46da8b648fbf03ec07c87de9063012c1218e468fbf398c6a88f0e8f7b1cf43958e5b0c3119c607d84730c521122324c577278d18d60b681128a331d8c30c44ab89fe077c90c444d86f617d43a0440b83da02b40d24407a446187a1f3ccdf23e50f860b887bc813300f4763400d8a42146c0068cf680e30fa41d784e8801b146c20c800d00e21c9c3928729080e0264358851f1a12130c4e689cf09020f8403583e7078219c42ae440780e2003420386b10985101e32f800c87c3103c3c4917080d701ac20a40718a36101c0068071091e33fa038c51b07c220c420c840b00e212a438d440b906211340e2840b10a61cbc25584e6889b0f9c4188407001a146c20c8857089a18d44e683a5001a146c2ae867119fd1136203851b19fe20c428c8419089a139c0e181c70c921d042578414896705cc22bc6d906a9101e4188407083212cc8d9845689671f7c20388530966119c00693af107912ce39784b30f11214e06481d10396146420c874110a60e8c1e0800d0a3610644e683e90aea185c6c64853896a137420747df8e6e101c0e5840d096a003431b83a70bde17cc23388591079140e1848396880f026420c885708ce003428c851b10a612a4257840722e227349d785031a8a3aec31983af0c2e3b042ff8d128a0714641eb8f131a9611a43a084d91e41101e233809910a612a420c87310bd6101c3ef850300e1214e00684190822214c20a48758a92156c339485b97e62aa45d983151fc9214e9d7885290b315e41db80170ab9215e2f983c10829214e203883d907a0f5c1ea8e9e9067119c26143af874a15d41d747bd82da00b23c4c1c5081213aa368c3151d99181695c8388804b00942ae445788ae148428e842b19ea032453644578a3a343a006c51b001a0f8628e8d0c8243103c208873700d7072c25a400d87c2048400684570bd60e9c035883115ba215a22bc51f0a361064302840e801b115c1f0812100d6146c20c88310da20e8c006917110a6071450186cd09d5003609087310fbe10641f080710bd6003423385038a2e055c6c64457801a119c25d812108ae106403583e10a361b441d18503001a0f8420c81210f12115c39887df08ce37c222bc41900d6048400683e108ce146c1d384bb0952115c2078c8f0bd622bc469842b13f51e2623380711bea1c6e20784110e624c1a038c4e309ca1cc4987404782e64a7a006c1210a42147c28d8047001a01c46908d1f1a4e11342828ac480e320c428d8cff096e10640358121001a011c28d84c321de01c48b8840f038a0e8c27288530a0a280a038c00d21de130c02381210a361cc427185051a2d0036090800d0a42147428f851b083234cc6918d2b082612dc5898d3910661c6c5f7917102a6392a023c121001a01ac290851d0a36106441880471a4634ac25b8b131a7220cc5f7871b082212a4038471b8a3614742908d23037a032453f842b1a6e1ef4184831b1bc23392038c51b0a3a27c42908d2313e61c6c2089171095e1cc42f788af12f2191464482b322f601c45b6404787c2) (ReplayFast.packedGroup 6 0x15d4609423da02608f47ee408f811e01ba2fccbef18320a6452c45898c76118a29accdf1461023e22d80570776035c047806d27464d040178041105616240f886c507ea032426e80f50832100429a88330e9e17e2419cbf70ea617e61ca838f1aca1c9419185f88a6b0f3c6048a6100ee026c3bc87811066206c40c87bf0a6a0f8a362c58923be015c9d183cb0a82152c975934c8bf30c2430385f91d1a2aac5568abb151117e65da8bb715762ca22c4c82b164e16249ad8bc503d61d5c1dd86c48b132dd4415808f164e116c2c48bcf0862175c37c861f0e4e17e45e28683965e4a0c5f045f986122b4a2c4c82b011e2c9c02b93412746116c1dd8a550d0607943a788b7083239e49a88b3315ba28e41bf85890bf22cf40998a5d16260c1245bc82b011e2c9c341874f14aa079402b93a308b60eec37c9407156639e445b935116662b7451c89510b122e1e15e830696eb015c9d1827496671d3c0f28e791cee2b7242dc4a9093916262c48695093120ae02b806d007e4d049d1808f08b60eec4158b271666351c589856b17e62f345548bb30ea2078c33c813916ea216a599c94917e62f3455484310636078c37c8e37167a2ccc5fa8beb06c22c4c778856b02722eca415cbdb011e30bc02b93a307760a6c5c392eb1a7634942ce899710552e1e0f880c901ea10c46894b758c8e0b82593c05726824e8c047845b094e1304589c33714fe0af46b24abb83be22da520c16f292522de3a985971cf120ae4158b608d8b2f545d18ebd16c11a0e5d58bf689bb032421880f4879b0a5c5ff8db3156d023e04784dd0799198e27f81df24ad1376079936c879b0f342e444d78eb21ae433184ba8117022c1f944a796ea3bdc5c343cd811e03cc9b683cc879f0f3c11a8a40879f3d341218f40879b015c0478405086203bc07580f308321d7c30c8d47096e4d046a3845b1ab20eec2eb83cd178a2e8c5ea8bd7154e2f845ed80c10bca078c3a584fb1b750f361dd83cd183233045718ccd198e32fc0f284fb0e9203042f28dba879b0a5c1e684b1186a30bc55b874b062e4b8c59f93391ac90f3614b8abb188a30fc18b9357170e04e41938c00811f023c3af8bcf0c3d023e02b83cf0192023c0f8941a811f0f3c064805723fa356403693a32682010407a81bf094e1ad435b86af011e12dc1e6854b0b0a45c43a083f11406108626e849c811f129c35a805700da01048fe845b097612a426b83cf00ae4e8c35786b7019203d40df86f912b225241938057274624fc4a1934108b63564210808f04ea32ec6b244a7879e1be402b8959129201b4020845b164e129c25484b70d89129e52a845b00ae0eec1e68a5d0b1204ec45b8a3917da1a0c7748427094d1b1622d805700da010459383cf01924e8c07a81bf0df225644a4894323fa35641d184bb0f8a0f042b586c508422c4c35c4b27a0e230245ba8b8707ae3bd2362c6b10eb2108426bd07109ae3102210ca5514722c9c5d68139224e109c18693ed17910f3e02b845b07760f3c3628949084226dc52a81e519ea22dc51c81390bf20c347748ba1178e475c9908b6099eb295418485f902720c9c51c4bcf8bd619525d6cb27175a2f3c9418309116e3ba2674c4ff1e460d849608804975b2eb45fc829f17a516be2d685af0e81339609c831526a9337e5e2829d174532ee36783a325ba1d042c48b24991315047394c6b8bf62fec1548a309843096c1354c13a3de15742d9829297172e2c66b8d2f250634c25ccc5ad0b6649d25b1d46717322d8c1b08cba97330d6c5cc4bcba62e511c5e542a3854a0a8c5384bfb94b22fec5e24c0b82ba343a5f6c6830276469494b4bcb8b960a42330c63708c5195e32b86610ab92e9698b85ca94bb2fb45d2829f17951a2652e8a70879f162434483ce880f1d7c2034c0998123f7c11e901c9813090c11a905e94c32984121823520d12986813823d1fc1290611e8f48914f229c5308a4097f70a9c6644bef85460a5c51d4a6185320a5c5304a4194820a8c6104bc18ff60b625a3c3a303fa16345a3915c970f2dd47ed823d20152dd61218cf896cb17b40a9408384ea020c1364b598e4e1cdc30f4b4b8bae09b25a3cb710ab92cf609d91a526fd2cee0638294967303242f5843122e12c4e76c866123a52b762cb943e94ff1a549664a1b89a6117a501c5b909b20fc21c5c38b080245ac008801327060f2a101c279040527c626984629387086414a4889861a0a7c444419182b60d7c0c841ab89f206aa47fc30d25cd23ee29292de91ef4b6c16748f18a8a176a469cb7511e11a0604882748cfb1fc427f86c302b64afc1af9395271a457c701867d0d02451a0b6c16d08aa1392457c03f1e551e8e1b881390f451c760e1835483031d2c0ae84f903010cd63b0833507210d1e38e834691271d846a0488d8ec60e42445c6d327e11b160f8936c899f1d8c730422b8456187a266c4cf099a1b141f1487b88be14da42cc9b1135a00b242bc8ff11f600b2428c695097d20c62d883f08fbf0a5c3ef47dda1fe43ec1ea90f88fa70a7c63b477ba3560752316c72f096917262e48bc518320a6c66445c98fa62ce22e0c5730ace439a244c5651781025e019919b0ef6025a172c5570a92176a09fc379027e45d415cc68b06050aae974819e84470a945ac4215a4461862101c62d0429002e11180491caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe6480813b13c106e618d8f2482f702dc05a8c6a81c331044ef817b09fe1d240ef925510c221fc3cd80e1004e15541d283a703720fe44d889cb008e266c133819124be2aea1fdc35f24510fe6a2c9282837305dc1d083a7098a06e408a944487cb0e8c1d389810a6e27820dcc15d09fe1d240ef925510c21e6c435851b0dca26c442c83e512da06e446c80b50f061e8c5048a3913210f9627f874903be4954430879b0dca21644d886c110c61e4c1f283f907f604e418a815087f7077c92a89530f062634446830926f50fe63a484ff03be4954430879b0dca26c4360885907ca218c3c983a3074e0b8c29b8a3907f204ec0a743f993de1e0c45043e58e924954431879307ca06e446b888d14720c248ea88c287cb1d2492a88670a360e8c1d381b911820dcc2f088d0837307c43a4925510c61e4c1d183a723b21c9c1c78309064605446e38133027212d44c2417b80560084013801910ae276c0f289df0e92038428d83a107460e941d3817b0f221e4c42188631d2e495420c84ed093a04b437d8b13008e4c64271871b1242070c397892d272a12d41fc937f125d05ee1d183a7168a038e672897c81c3277c32380e1091e038c4d8817b12520e941d38361250613fc281831b0d761b04271890882f70e941d3893d06c213fc28186bb0d82138c4fa40e387f6038424787490c8e0e941d380e309c625040bd8859070648c4431886110d6226443f880d037224f44fa83610ded06e60dc88e10df60c6c35141b986c23c8c37b831b121105ee1d383a509c6119c3a486470a360f9435e87270ec605ec489890911c223a448786c1120e0d7c1b985e110be1eb433b8679117a23aa0bdc763074e0e9427187490a36079492a885f03720d7c0bd89db03ca495443188990ec61c9c28c853b0d4a1a8c33c88bd0b2e263245ec3a3074e14dc1918b55133d22861d183a712a614dc4b145198e4e0c2418a814b0a3225545aa89528a331c9c1b98ad1016603048aa899d16aa26020dcc93d123224cc49c86fb06e61b0467740e38e92191c35d872503724c644a085030a32242447088e9120e077c1b0818310ca21648b293b123b2238c45e8299265e228405a80e3120227e448745198c8e1aec28187250e92146c0f2925510c6217c430889910fe1bcc2df851906c2216435ed3b10d79146639886bb127a24641b986fb0d461eb418d85e110b2146449c46fb87460e9c33b8679123906e639886bb0e5e1d2428d83a3074a0e9c0ac81c3038a12d420b81b909fe238449e8919125e24b40f28373027619dc10941b987461cbc1d381c3096a06e439286bb0c8e140c37d885924620d8443188e1127a24bc44c831b0a751bee1cb832f0d7b476490942138bca084a1f2c3a1074a0e9c28186bb0d821af427189f51266242437d811721fa441488683e5089103861fd848f155a23bc0158021004e006442b811507460e940708419134e071446649a788320e8c1d281a3037a233620889fe81c31d240f2925510ca459408a81a7012245044668bd501c10fee233848f07f604b44d34ac1958221824d3caad134e23be27889ca87f7119c24b83fa8a0712ac90c81e511c10fee3a483a3074a0e9c2818fa71f4a36247d48fab09fe2c4c470931909c607940ac81c3038a1cbc35d8731096a105c49783fb1259140e32383a10a06250447749a7874223be7d98e051ef1140e3a483a3074a0e9c023931909c606e40e1872f0e4a12d4281835f06ba238449e892f10b204ec0f28677072e0c2498645038e92269c4778921133e19dc09d81e506c24c3428188589a3f1d5c3a58a049a13259c14f89fc81ff18c407f4d0787460e94219843d19f3032420b4cf786da0dcc4d8896699eb0ef45b04cdf8eaa0a7c3074cbb8bbe1784635c9e501a6259a5eac0b7016a2f52622c74b0de527e620c89f8988300ac01080270032215a61fc5e113cd30064cf804713d5063e0ee815d031d1bde360874b0ded0cee92187be84ab07243a040fd807615cc12a80fc85771a2c18040ff81fe0cec15d916923c92fce0b3835083eb07d42b685a725b2466a5f7c5731c352fb63a491c497d7055c93a4bd786fe21643b0c76107211c7615e830105fe1cbc38e4bd592be034c4e24bc7a3fe2532253c72f0e1908fe253823e976f059c2054bad8cde1c4a4fcc3a3074a2aca4a0cb1313f225025d5c4bb0f8a12d242cc02b0042009c00c885893632d1c3fa89b09743262c29b89ec8c1b16fc30648d190da19e433b88c30a6e23425bac1b9072d2d1e010801900d12cce888912507a644d2500cb3314021d4c5044b338e9a1d3c4fe4b29865e47c24fcc9f91409247648e8537125d27e627989f8958b0e941d38ac4964f1d8c9d84b13962613e427f89f2962724dc278893295bb04b424e4ad3857a0b6a55dc35f2719034e2fb83a3074a034c20b4ab38bd6103a556c16926312a26398841694c307ac1ae8e068e2b034c38a42b9857a0ae2429c56f10a529762a0854d0429295634583012476050a3f6c1e5150a1fb45b64a3986462232341c68317b522de2808b7e811f023c02b83a300de01b49d18943018e00fc415858d22ba22dc1938275172a18ec4a8c65f098522de047806f018e34f402b882b22ba051c030926300da00fc9d1915d04be2d1c5ca857504e920ce6358bdc90574c5c6ce82948d8b1c1c38087408c77) (ReplayFast.packedGroup 6 0x1c7c73544d7802e007c03442b985724d3a1f3c01907cd129633c81390f261fa444c815116da1a8c08a9378887717dca2343f98952317a1f2c6ab0d621d021d3c6130c2a18ca1d2c6870b1d0e8e3de922e874317ac64f42a3840207fc36c835882c32ac44bf40e1914e28b2015c4eb09ca1b3428b402797f60a8c41940218eaa35a200cc9cf188205840158753004e0384010801907460e9c03692af1c2a0ccc099811505c21aac3348aee8677078c6a98d4882c300ac213842b0cf62352069c1ed268d02de3af92408057058407080d3016e0ccc12691530bda37cc01383a30742296c20c833510b215640158b4724ce347c1678c4105b60cec74689ce81a7009c1d183a101c205841998a5b08320cd442c83e513fa10ec069914d07490f9605b898d004e0e8c1d080e102c20ccc52d8419264e2164487813922f227f21eec5e522290e96013817a816f038419380b682f71d5c65241618032008403640b791420e8c1d3853702c2243c0bd89ef027627f401383a3074a02dc8bc417b82c2235c0b0890f07460e9c29b89ef027622840138d7b13f9058607083a3074e14dc3458d9f016502de20c8c8f0f05009e0138c4081671d7c35c4027968e0c240708d7910b20c3405985590056008400c806d049a009c05b923d059e0cec16d40b783c60384010854f07460e9c11885370d16135c68f833b0d721ca43af876313de279c4b486a513f9009e2fd8019004201b45a3830901c235e442c81e3061a02cc013855507420e8c1d3833b02c202dc4d1898b197619ec29b868b247a135c1338d09140a18241ae80ef24ba30da05bc0b3168e0c240708d7910b20c3419d87550bf6078c013855507460e9c05b85370d1648f426b86b904ce1ca43b1817b084e14c4432888307ba2f5c306826c87bb284c14f895512de1b0c3aa8a13053e180492b8a61184613b44b28aad12310cee07083a3074e191c5ab86690976127c29b8547131626544c1835d1c0105863aa85fb0032008403681e306da19fc28d80d7074a0e9c33d853110c6217c3c9881d108a0f7419d871b02c200ec3db877f0eee156401583a3074e18ac31386250c52436c3d682cf0bba177c1f285370ec60fe4252471ba06618a481c433b81c21a5c1d3871b205e40cc81c848901de11bc19d8f488e37035c1d2816100761edc3bf871b0eef44ec89780ef0fde3db238dc0e10d2e0e841d183a71cca119c88c84bb0f8a50140a7467f81c21a5c1d083a3074e262c29b923d0976342423390cd1ff642bc86b86290076399233dc3a3074a106420e8427191e279228ccecb09750aee3ac89c08573459c40740b3917a0c344be88cd01c21a2c05988bd06da0e9c1d2804706120e8c15c94390266070c0dd81cb0576347c5b78417119e23844f189e5285224b215dc309117a02cc46688d101c20af415d82190d1650e41d183a70a6e078c1d280470672347c28c896513e61a9442b451981c20af415d8219041a0ae40e1868b2872146446e88c111aa13c42f2923110be1f3452783508a33038434594391a3e0af415d8219041a0ae40dd81c302660e9c1d28047074614dc28c81e306da0ce446c89ed12ce22e450285e50d82238449b894102ba0d843bb87a50f4e1c6c452884b0f9e19ec33f915f0f962252470c3a7074a011c056840b268e143246cc0e10d1650e468f81e311b2495427889de91b3038415c813303c6218c3c986bd022a053a468c37d178d233606b8b46816702cc45e80b7861a25f2059c8bd061a0c5c059830901c20af415d8219129902ce184897d119a02cc1d183a5016a02dc4b08b6f082d23364be8309119a038434580b307460e9446080c1119e2a245aa48cd92fa0c244af80c101c21a2c4e287630e622d52461c68b060922f618488a190b21d840704857874a0e9c600471b86e6084a282c6790a091bde33c830f0d45151e1d183a7133e14dc4b9453b8e5e1c3a111c3190445141618a940082f705ec61f89608a071d3428144cb8ea20c6c61d43e58bbe17841f280d3114105ee2ef85e512d1038607084c282bf055c59d40e181c2276a090c75b0bae055c30c40e38eb634fa070c15f07460e9c260853701c2310420c935112f903860708e3707460e9c260853702be03841d2817b02421e0c0158021004e00640718e9710ad038e3a7851b0a0a0e941d3886310be1e4c071890911d6151c487890106e2165c2ef9133225a132c3d6417b81c210f40ab8d0682bf3c2c07083a3074e14ec4f685371316242c18a817b02be28044fe86f7126e1c6c3cb889d19d91c6e48581d907460e9c29b92e71315057e0af81e325d621620afc3a51672279418a81390a0a27cc28e8cf70e361f9c9af820d245a259c060877702ba057c49b89a30a162eda38dc8030e36268c45e86f7126d22f6975885906b639d238dc6cf0cde41ca0bdc90b07460e9c29b898b062a04e428289f311aa07840bd87911bfd05ee46a817b0a3a33dc3f387770e3636f40af82b327a2268a3d1c5eb0c311e0e20d842713cd1d8e1d183a519f11c6e49b8cf711aa05740bd87768df7492429645058a0a2b1237bc50b07420e9c3378adc8da30f4c7c745478ab2151c2aa854f07460e9c33b8679120a14dc4754345849e0acc1a246bd857a0b62352c5e52825038607089ce8a770e8c1d386770cf22e8228cc51f0a3a27aa281c5970da1)) (q (ReplayFast.packedGroup 6 0x1f342f2c5e50f3121666678c1f18d2205c66e48578e6e1ca435c478783c21e1c51544078b0a28ba00cc019080d212e00c8c46908f0064609463b803218ea32bc0190cad211600c8b249087006452e483f80324c6a419c019115d01c600c80708133006404c4821803237aa1f4c01907d1085600c821487c300641f042ab80320aaa407c0191a5902a600c80a88fef006497447e18032373a3efc0191c551f3e00c8e388f97006495147c780323b423e2c01913791f0e00c8aec8f7b00644df47ad803225e23d3c01917111e9600c8efa82cb00640b2478380322c8a3bec01928fd1dde00c93868eeb006470f476380324da238dc0191c391c6600c936a8deb00648f746b180324bea355c019253519fe00c92228cf700648e346538032470a31fc01922c118c600c91628c4b00648ad402d803200b22aec0190ab90bbe40388030fd21fc4177460d827645e2232c63f09aa1192301c6eb0b8d16ae145826e8ab722d4375877d0f0221c443e86530a7a22c22acc0370aaf18ac73241fb81f218ac0fd438583c60e1212ac1c704a90c7e0ef831e8aab077c5f640fd88d203f22a8c5e119bd0a8e2ad82a28503113c140451d8bda270a244c573091111162b38444890f07ac410438783ce35f21a3c01904ee189c91a4341862220fa19fc35f11e90ca60ef9224863f1d2461142ff83b24fb2173cab910750b2e1be87f6856f076438c42a38d1e0b2a142c75127810a062a693f484ff37746c1425986363bc2109c637108d083e0ec8a8483030c546ff416382c62a320bec30d1d0d05863a8925a8007135c306800280cf03248b8402586660b6a00bce97001b0c5425288628007019c493820103fe000c818800d06b62662006c01712f60094006806782c2035c4d683471191003600685550c4e0a7c014c06713a500360be800d041e0604313827f0502146c001837303fe0cfc1738b4b0051083e0f581e903be248c1a388be80531d5c3a787531372180c503400d802e05f410081ff000640c4313837303fa268449a898902b606040b0826d068e019c2df89b513f637f40ee87550bc20a7c006904504fe0b9a00bc9cd002e05f4012833f0301005e0be862703fa005c13d827f2089005e01280031806175c00b817d135a07ac313820113a6178414f802906824202033c5590005005e00f801705fe0d1c03340298a36189c1b9820103fa1d5c939880b100606dc01487ac82fb000c0be91df02c105f6012800303fe09b42eb89ad02fa0d6c493417d8c4e07fc83a829f13a5009610081ff000640c44cc4003804a000c630830903fe09b44bf83290c4e0dcc1008325066605f4142874b06c2083c15b891f11be24ec48d82a306a60d4409c86791b0224c435d81590a3a084c12c892a856f25fc0ff826d050a0d84107835d0e96189c31280ad11da25c44d282b711890a163138993122a282c0f181390ea219e414280ad11b60ade14e81ab07190a16194862706e608040ff891f05460d4c1a88d8113ee1aec0ac851d042627a412ccab116720b920bec17d1326245477c8a0a83571294403417d83fe09b42df897f0e9606ac10788a3100e201412c887f02fa1bd212cc20103fe1aec361835311da25c425289a482fb25fc0d5817d041f079c0f188bb015a237a0bec2010c8e0b7c0d5817d1236263c325820e82fb228c40387930402191c16f811504b205f448842599146201c3c982010c8e0b7c08a864b041e05f446f420f825a271a0d5c74b03fe09b42df897f012208040ee8f25101620143cf887f03561bd432382df022a062c0ac815b06a226620d5c20103fe1aec361835313310606313820103fa07fc83c908104f24142001c02500060ca431381fd12960a5c678897f015a247c52540298cea50aa012c3291359000e4ee820103fe0d440b3867b06720ca431381fd030206ac142820f056e248c14b897f00061f7c7ec903b208247942d5807d04b21f1c3e18f810fc21ebc16b831f209d000e00c8627052e0a8c107855b0a92155c0fe8551070e009415183390ab6080401481fd03fe41ac7f0903f20a61bc4376856d0b52419c8368003090e41921c3cd8120910c7e4398868856f0ca40c083611359000e3188003056d0a164bb8361123506ae4a38361122d0606194862703020a1410781aa830308040ff835102ce0d4c35d867b0546189c4bb8987128a246c14b81dd09f20602142c329050a06ae10081ff06a2059c1518947129e245c3a581dd035506060c0925f25750a161948339054608040ff835102ce07f481e81590c4e0c7c4918931052e1d2c18583871016200c40087cd050a19fc3ba927e8cff13c449a431f83fe08041a986bb0652189c18f867f135a0a5c0ee92ba8cff0a8c27c89c8863f07fc18f4329868e0ca233dc20103fa07fc1a983510e5e4832194c32904020b6c16c8603092e21d2194c32f19e10bfe10081fd06520c0417f8727072f06ec1cb46039bca080419882d905b619a4301462792ba0ba617486a911910ba606b84d685cf0d0417382e9239906ae0ff826d04d616fc04881aa8c4b08040ff8bf28c1b02b44bf455983fe2d2a2aac1fd20890d1e0ff91df25d60b9413642ef868e0bba151c1730545153e10081ff2061020600c80c906f2051c34a948f1a9e51fc04080f48a8f1cbc3938b7506a90ffe00c88d2877b0ef4414884307fe) (ReplayFast.packedGroup 6 0x15c9d14965864e367c52a49638ebe210c9c086190d72179c45d43c98af245aa01cc0390792013a4b0c8bf153d257e7ad8f5107a63d4a4aec88b243525567f68e1b2131190632082da92a70b0c312494f81e603bc0018165268d25365668b03157a205c58746d19f361b447c8494b99fe217466049499fea386c8544947a7721ccc51f8ae28e671ccc8c946d381da1b4a19ec139067a4d7a4a2d1e121de12d24a0c74d0d4d1b4e07380bd0c490d661ac86d30dad2486419807b021502fe1bb80bb017e248249ec127005924ee19980b292732b1c5738ab507ba2b92054d23b0d721a2c11840a3814602a249bd3c9093924d63d28631009d24ce29986da84ff09fc95492b1204524c63ad8618925f37b48ca8c5e87fb04041fe4515891a1452496c32711761ae2471c01b11c5011e28b851308fa011a495c7df017524a61868bb8924711a423d912092431b4c2ae48e38022238a47dc8fb0d22157228cc5190985247e0f28a148ef3233473346d78dae1572399c733062a318a349ccd716160c3463f446d88da446a347c6930d1e1572356c75904ee189c356844d0cad16e62dc80ba84e709cc74a476f8ef21dba359c6ad0d6602ea48ed00320160f4c802491b82161272363c6c723b5246635786b70175245e001865311d524565ab84c308a2049c24e49138ad61302488c72d0e7e186242dc85b09811f763ee8b1522120f4c880490f8c6236aa485c0030f4a0d5a1e2c3c5098124261618112920f114476749058ebe22ec480c7df0d710e461c78391037a4b5247bc8eb0e5e0aea47ac857271d23be00181c5037a1f3c0cf48ed80061d6c3e1c7c30c310bf610680b907320bf4299855c91d71994474c7590e1908be11787f70c7e013a471c01d101d23860e281bd0345237e39787250d7123760cd8197009d0f8e1f183b50a19236e220839905bd236601f82e08293052402748d78cbe0b82468c24b25110f2625883c8918b010496948af864a37b2448c1f101e9208e37e87030175204645d88568ba71d7c36785d30fbe02ec2f487e08fdf0b0c01647eb8dd61bc485247d180a24ad23c7c1c50396044a3c5d0c71fea430c7aa8b490f07061401887b68ef70f842734123837e074407a403180621e343bf81228ef302243be441b8836185a3b3d0f1030a3d82301c5711bdd16868d386028a7f1bac41e43f38a7a168422484c507e5037e06f80330a7e1d9a3b7c109009d1d9e01987ee8e83401c847823520ad07e69ef81f90ef108ee11d82411fc5106e5cb8949052e0a9420d8c388e7b03ec0c180310f160002270c4e104a901d603b80748e670c3418d8c788e57195430446cb9ad6186a362c42725791ac6214817a8c9b3a5c8dc8ac28c6720ec67346178c2e109c20e8a3310762f8a30bcbf1146a106c41d8be4872f0af41cb426584ca05bc961446b80ba016402744698c2e11a47e684751f6111a6234846b1f6d185e5118fd08b5f197c31d45918112013a255c6c306be12aa1f7c3250f050fb61f783ed0b72139a2c4cf5b1ea20f4c32a8f528ac7019c1e5405f8ada081201cc03900bd101e01c8406874f00e41d343e580720f92299c0390b5d149e01c85888a4b00e4362452380721dea277c03911ed113601c844c894700e4721413f807204fa250c0391cbd110601c863287fb00e473f43f78072362a1f1c039173d0e7e01c87ea873300e496d420380724ce2085c0390215075601c86b0838300e48e7411f80721b2a080c039241502fe01c91b4817b00e408040bb80721d02027c03903a9012e29e83e28073149425d804f0096149c2928d4707a6159405f84410072070408f8467091e11f42778eef1dae204440c88150c5203ec41b878f10e2383c25188af231a080c328404f809e07041fe811e809f02ec05e8d63017e364c0278ec90382047c56d847d1d620e64448878d15be3a121ccc0bb017e070408f80bd15b6119c1cc804f1d9223144114399809e3b242b1804a817f070405f811e84171f4410540bb9d5602ec293899681771cf4395861e80eb494c01987d0809f14cc0278d630c9a3a9c0e0811f0e7a1cac293804b0ede2c1c6ac8ec31d4202f4755861707ed013e2998075073200c4027407580ee01d4250404f8382047c6a685331d6203ec6ac8ea10176013c2c88e71009607dc1cf87670f5e11146e2420383b22cf203ec39d03ee01f410144f78ae2374a250cea709423862277c56500720eb2251d18f0072128a0e4c6eb0a21070627784ed0382072427b8ae911a113de399872b28dd13be27b852309dd23561868c748a4713b40e081c911aa068a277c52309de343468b84f519fd235627687330e5604b43878665242113be46a84fb09de344246acd0509e233f2469cb1715f1234629188cf919a345c68684f916fd23364648b8509e22df2464c4f309fe344227bc52309ee232427e8a6491932df42778b78918b18a43158eb11aa2395a27bcb7f09ee33fa342c6870d0a1cdc3e3938e8843136421048c18eb64bd245fcc65151e0d7454848bd8dea20fa2a3c35d1ccd0e5e191854716aa0c0c39283969177199c32c855c9173327c9c9867e916b0c2426783129163093403748af81f611c41df48a799020b3a450c1390709017e02f8d988db305cc36c93fa83431fdc0d0489581a200b243ac0af014e18c2439c0fb089121a6366870c8f33))) (q (q (ReplayFast.packedGroup 6 0x2044077861e852f0c44578427192522aba00fc2710032184c14b80190ebe173c2ea801f0cd21964190813112e5007e480801f040247f416e42978baa173c3af80030fbe2404482866907ba47f46e580550b1d09c63af80190c3e000c40840198242006212acbbb06c20d6c5e1423584fe26dc121823518120f4483140c1966e2cac596401981820e0406080ef003101360b586aa8033006406082691c22242c06092eb009a02b44ab86cb0fba2f3c64f83cc838f0b0c1a84019818203bc70880c104d24bac00185d5015a013418485e70ebe006430f85eb04aa255c0e384b70d960f1c3ee41c795f6071c6634255858a0d4a023c527008e4b42060c00301820ccc135825504c2130426180650f4a18943188451024e242212ac0c1009a4bac12a833312ae0f3212ac0c100060ccc4bc83e68183179c35a875f064203041bd85ed24ce17a2060c275272e4d042f383a125d6030435786b5009a0c246b58255096e351c6b285d500061d7c1388613074a02fa138c003127e222c00c42558262331c28b8297038f345c5bf940b19fd03062f3875f03da4d04138800326820f9c20c81ef03da13742f386af0ebe013418485bf0c260f8c9a384b7150e24cc0b3825509da153435d8d55245a253442c81e3038e0e141ae8d27189e030469a4385995a317460888171961071e0f18385038e1d2c30243e383da0f8a14bcaa9157a2c2414b8476874310c41d045478f4a23ea287c74b1b4a228a1e6cc7515f6331c64c8d1487071c4c434850e838f313c14b8bf481ff01ec46d404d82422434026838080fb24dc16f404d9246243413485cf0b7e02ac05280ad01224bac00181c704660c24125806301de03b40738d6b0c4a130c260838316b2384407b8921024e119c318890b00f6013c39c84b50efa20bc48d8513119a2f3c59c86470c3e0f2c3a1857d0a8e03fc4c1906f225641fc7e083cd006e013403e4547919a4954430887f286a33ec2a38ce90de61b045af490d84ea243421881c704d6172c49184c1083225742df92eb000608cc184824b1ad603ac079922d126a3594044897b131124d60328377148224d24bdc4ed12f623324c4c4c308ce0f34099804f0e6a002c2938bef1bad2436491895d038e4bac0018233061224fc03286cb0496018c26184c11c2209ac916884b08ce149c94c8b39119a24344c3d02d17de44424aec1c712ba25e64a784c292bb000c1f3494b92ba4f521e6c383129614ac431879302aa22fc1e6491b87c200b4289891a821701943128631021612d24a5ce690a56218c430879310fe252c0aa813918da31bc62b874f2719252e5788ad50e924e3249cc1e515c5248e19981c78242071a47dc08904cd1de66498b6706be3332303d1211246445c23441c7838e179e9758336838f000c0e34527a596144a27dc10b0a4d0ed61da83ea879b2bc45708b05237e0d6c4b043b589f613f45c241c7a5d60f340778275038e0f3419080eb01de10643af86131ad6179c35a84b702620ed41bd929112f10ed6098934106420c2428b85cf0baa1f7c3af919111b60ed43e344538e92114a1dad3971aca163c1da808f119a118c670894a8bcf0f34309832101d61d7c35a85e706f64a442f4d22d09de35dc16f45e7879a03bc30984312682173c2ea87df0ebe351c9cb858f017e3592229cac10a5d071e1e6934101de03cc3af81c704e3186465e924104e2179c3038266838f1abc1e680ef268203cc3af8613038e12dc1f1c3e307ba35dc9168d64838f0f3430986af01de03cc3af84bb268e04b40e388db12650f7664a9140879b000c1f383a1079a1d7c92692eb061250d41ee84b708a50f761ee89390e924d5c74689ba88a733345718b6719821d2497143cd87420c244a183e726821d7c5ac924d0c36384430f85cf0baa17a433f944711760f3425b813108a624fc94c88fb0ef1114e9d182df276a2c6a1e6d3410c36511c2ea89430cfe38441f3875703d60df425d845324aa18bc4318793079a1a0a229c4ed08a6233247dc88b28f123d69268b110c3d210e346844f039a12d215dcc61057631843ad89112702210c47a811f0cad0abe1598dde845709e4157414381e603ac0274101841a02e40fe875f0456186c7088b5912de040435c863902851d0647d80ba863f0d7c18f40ff9ffe40ac8128fe701fe403a31bc637022508ee5508122846f1d0411d8236930b3fb47029098930742a47028ff4926705a449947bfa6021efa4b3c62901f6260a26ec4dd12ce26a21dec1391dc5030606083bc87c70f8c8fa47118e621c424c1d3cd110926060928129005924ce0e3825502ce24ca1dec13b02aa0ef43c847e189821a54531420b8066082a098c03f064204c215dc7e10d0e0aea408c5e70bd220421cec0b9020107d61ce81f492ff127c6c3497d87c213924bdd0ef09c925e627782de8ce715d43394171884236020b7c17102de1b6a417c3e1105d25de19b8973859e0b62496c2df26760b3a450c68b0a6624b2188cbd3062231ba1eeccd518de338c1ee8c24870b22841c249718e92496249cc93915d50e165668385190925be3af8b59003215d435c414983820522275c6910b1d13a627484eb08fa48021c2c13b0709096609d8258845b17b411646838d062f124b6cbdf154e2ec49a88bda846f3fd48258237211d1c3600186570e1925a631f833692cf) (ReplayFast.packedGroup 6 0x89613585b302020ffc08184a30bb60b842bb8dcb141d040613585b300060be419b806f07fe1724063825d0202055c2ec8b3b019e1a3c179822507b6194c32e8a3710661912080c26b0b660ffc2ed857705f21724001808f00de137498b843307ce08d4080452b9702332468992831a350be619b806f00060be413585b3268214ac0ab85d916761a3c5ce452b866e0be46b5852b05a229fc260452b866e0be49a083ff04d616cc2ed84a30a820b7c15e8d65262e3894219860885f30cdc1bc805505f209ac4ad84dd23fa208c5ca44dd84d616cc19b805507fe47f4a138b9489a7411c11c8fee88c30b7c23086e088a3089422844cf844a1572256cb811a360d8466444a3a84e16cc13544a18aa623c2231d20315321664508445185120f42218ca4b12a90ffe00c806e87c706ec0cf43db85d2211a1e8c2e90c750ae60f182b88557000c15543cd99d6243a1e2c7510ded0e862a783fe873b4e4441f43818d2a1eb21a7c2e90e3509960ef91a08197032c132430b89a612142a183f1004615142314305841a0e7217ac51f26250b1e0ec93fe85771d349b842b98bc22222151c01b09450a069fc8718845b175400c84d70f8e19fc2c7422b999633343258cc0844f0b0416c41758bf214d206ac0d5009d05be0969294827f10a415c40f18c7218da074d3a3064205d40e0402b98a646bc185401987b60064078868b01d200ac74c93a3128604fc075875f06f222841938281232a259209fc01901e21a2c3af80e90056187ca03822d060d03c607880a5015603a4015801902de173c2ea826924ca000c31f868f060e116c4d4813e82df006430d843101d204fe26084c314fe018429b8b4309062e52085cccd09fe2d9a078c0e9003209d42e7802b128617543478e99027e18541bc86130176175c21880f10982042c0a38a7f0f8e050c22d83d1069e09aa09fc02b01e203a400c940716b20c0c1838d7708b613042618b4305bd03c62f688e3245a006411286a90056357401f80f1086205bc13a40f1a45a006411280c70d5203a430d82df0b5e130a074c0f101d20e02080c1030d0503c613a80e985460aec00c85cf0ebe08ac1349265014a0804055863f0baa1a3c01583051202040431c80f101d21f1c09f82270d550aee00c8327054708ac00c82010baa173c34782bf05821aac3e3867f044e0f142c7422b8032080416082bd0f8e08ac015801901d64d046b28281844a45ca115c20100320b043e382bd045617542e7868f0056501c182827d844a4d046b24273848643b2115c01905e648b417a85d50402173c3478b871aca4d04015c019064a00aa0b7c7c70217130414084c2805700641ed85cf0baa00ac05580a50546000c3e3868f04421f2a015c3db00320de4630923704421f1c5b882c1280e0e9c16d401fa7f21f2a00cc019070209d400cc10b24ca007c063802b0032318412e85d50e3601942f6880f058e254416d410b803e0064630802b02de0294126820d1bda03bc07680e701722d6408584c082df09cc07580f30c2a184c0b785d5003e018c2e7801918c200ac126820d1bda08c405c858b0982042c011827d092e09ac11582d884fb007c00c824d041a02e42ea85cf18c200ac13582db045708ac277427382de501c5ac801f005600641268ded26ce00ac5ac94070032130425a848305c105be261802b803e00643af8c610d0a02cc15d802b06f6031c9168e7b24820e9c10e863a8057007c015875f003203bc47a824c8057006400f8c6112c600ac00f801918c21a1405985d50b9e16fc32383a10ebe133c45c88110cd21964126841901e603ac25d820d00c202e405d810b0d76008c0b7804f026612b4135824f0b96098436d82cf09ca0b64276811504e6331c13e8c45163e0c34646427d915622943c987cd04fa2af42f28b0284e709cc49c852b08a6217c66a8799184909ce0f5875708a609cc5804263998e235457d4097861a31f2015c01f0032318434280b3274e17542e783a101ae22e448288110cd2196412680f301d612ec106806101720e7c085807302de013c256826b0b9609848f0802b02ee24742e080971eca3d741e98f5e8243098c137401f8242007a086c10d009d095612a8956874b2bec56b8b010b062a4a188c26b06223592185cae306162b2201cc4a10f8d007e00f803900320e0407782691c22000c1a98357021a1aac02b8b19074a22d452d43a580062d643af86b923ce25ba1a8c0030ec508ae1bb84c309821d041a682d9092e0b6a01cc2750072007c115826b24ce4e5c00c86150c26000c2ea85cf06ee13041e68741007e0c461a682d88457007c01c9267272e24fc1a881ed23ea1b8c71340398032007c93393970ebe0ddc001827504d620442e785d50c3e241421880f301d60e94203834f0071007e18880ad003e006426785fb01ae0e041349265272e08fc060831320f64154844822b011e4372188c31104e90f769a0832100da13040e08b1b21de05d21e8c4c10e821cbc4a243cd80da1304261805709d61f1c346844f16350956a3c87788183095406043118622007c1a88019099e0e121a8c019099e08fc1a843c7a12a0f5c8454385a41e15341908d5d007e25da1a8c3130d050c462e7801903da058c001826b07ce184c30a934104ce464440784ef007e0b6200fc019003e0e046688962803f00643af801f0006)) (q (ReplayFast.packedGroup 6 0x6406b803d1aba05cc6bc88c3047e4e9c42b88df0c2e423c74490c721922ea486186eb04e105ce03693a300ae0c4c58c807700de03b40e080ef007a35746258e89274e4944956854508ce11fc0b98f952192431c4db90c3218207c601b853e82e701b403780ef2746015c625869701ce006401e8d5d0642265c208933505ce05cc25993d503e20c9c453436580ae1822189c06f00da01dc9d1805300ae03bc01e8d5d062635e446183bc862701b4037807701da4db403693a300ae01bc07782bd061200f46ae823500320c4c11ec47704790c4e03693a300ae01bc0778077057a1abc35b8309007a357411a80ad01da070402980e7096e12d426f81570d0501de03b836500da01bc9d1805300ae4dd4260831314c50d9603b806f26ea01bc03b806d015a0df400c80ed27460704029805701de00f426084c306263c141ee84b5067205cc24082e70fba35fc4cb8c5506ca221413f43658f6a1ff41b286ef16650c4e3938695080901de2a7855701d201b401e8d5d00de006458c93a300a6015c07780d706424d043f08a6306261cdc7758633101e106c03b455781d201bc03693a300ae03bc01e8d5d098215ac1898a5a8a9f01b415e938905c203a6037806d015a03a215ec06d2746015c03780ef0c1103a6260806d2746015c03780ed007a35749a08337269629fc15e80e88a6b0de4084932289f700dc0fa410d90f612f2084c109021901de4db8076869735941a5826a89c337342a989f089bf138427d42bb85763a5a269c4d307e113763ac86b889a716d42dc44cf81922242259cbdd084e2f6a23bc5c9266a265a123c4790ab509061238241205d11b60f6933a847b08f45ed8bc50c1a2f62234cd47093217cc033427384e6401a232c5bb0b6e1aca230c3790d1614ca228c5d9120110c63ac8900880b476419b43ff8eb21c3a1fbc5cb10764cd4398884a879f2f2c04542978c0e406c23487d908f211b2138c271052d0ef60158a5a875b3c7c167438589be1272198c25f099d0a06345828080ef01dc5fb423d95fa2b8c1528aa68417059c47d41f1847a08e47cd90d70ab2421a0b4c0570809040621984170117226c25993d480db01b413a4077976a2fc49a88aaa8063060c018406d820201b43b08077128601bc1ff826b0b66022c2e48b3b10ae17d445d408b86424d040378d5d007e0b641708659011501b608083ff079e01b20a4c4ff152901b66b5814904d616cc01f806d00a64d048c8806f12860c843b18d77020201dc04783ff02d204c40f683e707ee080c47d9317086507567348bb317ea0ef45544169870a09ac1988309025a172412d931704aa10cc3ee414985be09ac9a08101066201dc190806f07fe052412d85c8829309ac2d98327059e15342a2920f070a176a03bc07702020ffc1e7408b84d6256c045939725260b3a045c26b057a11446b24077820201dc045803f05b62134036805300ae0c849a0806f04d6464442b8609101e050c1a58d6481170b8403bc10107fe0f3c0a4928717260524269810106620c9c03780d706424d044a18697232209ac1c285b308ca03cc218803f1b9604c40ea819502ee05a40b388fb262e203c045807703e2082c1d68fef1e2e3d421d6cb930b122f4478b84751ff9082e5df8bc906ba2fa20f8cb9303e20eb45e8820b08ea435c11c8ffc88632e4c2308431075a07c47f78f5114523e3a230c2df04d61b8423b84612792117c321902114360d3499d929888cb040435b806f12864d04269832102920e148c88b930662035c34b83e702621374232843117922fa41b08b3089bb2e4c0f88a4b075a119637084770c121a7420384a908c905266b581010d2e01bc06b8467172626141d690b11fde3d440198557210609ac9a0919109a60cc41938321070a137407980eb096e05240f88f1702ee0d2c06043ad9c0a3d0c7fe8035075a206440a878110e200049ce81831fd20b447b844dd820201bc9a084d309ba0e168c8815716760e1448c44dd80de250c1f3846709a6040419883090d062c744db83d703e1134e080832700de0c841ff8d77241e4e5c2a6858725260b3c1e782de8417411c23a904e80ef426c8508fed1e9e01dc105411183fe04449e4826100590f3e33284a2864732d453d42f396ba2e341ae8b6a847b3e048278559208107c626990ae820304040379375020201bc3fa8323272e07c41ba84dd011e476439482f326823594190934101d635ac20c8003011e035c1ff896d086614d460483cf082e20c40b981d5098643bc2338e05047a3dec39e903285e7040403787f5272e476439483ff1076265c17944dd82020c8c03781f123be1fd41ff91d90e4a137420c8d6b0986119c58e853594a225b226ec003272e0ffc49f83e701ea030c6b2835505660b4c161876300822e4c2618467163a137499889b7129113762ce8597166a2fe45f88bb50fda2aaa241c6f505290e163678d6485e726dc4b6427d85320a9c6184225973249d40ab85da8203040403783ff044a0c4c135827d05e6055c2e48b3b04b60e12179c101044a0c4c13e83ff05e50f6e2418b1a85e709ac2d984a30bb6172416d82e10a8a096c9ee427d9fd6130c2338e051ad6422a112c101000609ac2d982250bb2310c3478845287209f44894225820209ac17983ff0946089416d82e10b920afc01f82f9819e1dd2179c95b1225) (ReplayFast.packedGroup 6 0xa4414a82690469095615a82ce82470f3c1354035805e00d42d69427006a0da4017802b05ca0ccc0b486550df200ac032840d0b0a1a74645873f0e62092c02b86070246095405280ed0f8a0b7a12ac93f2892130a091c6f900560c2411d84cf05a2048a11dc0a50da5048e49f84c306aa119c12a898481fb0ae47ca90c108e242a201ac02f06d203f42ba8057006a03bc25140fd805e0da402b8c8907960b94250802b0666048c25884a9095e0cbc192806509861d9407e849d05760f9c033851309b208ec05d42bb80ae03bc079840102c6144c1f092990e6a050a07ec02b0666130c172832f04962cec2df830905a204b411b8491014a0d9c13585f90b66151c03381430832002c15d8e911d1e3a2c6df80fd1ca5101e09c8fe486d300ac1998057005e3224015824b07964c5c21e84c308ce08cc192832f040e363415cd0a917de3fd2103ca7d1486287450f8d8d26a1081632782368257170421d41239912126201acc89278e158a017c02f02ae18c401a40ff9b0209aa01ac02f0056018c12584c3098200d427580030c2e18ba01ac4c3005e00ac031803501fe048c04880a500f6000c11b40ff898212a425784c308ce00ac1258b3b00c601948ef85d10bb216fc20380030b3a127409584ef0782265c48a86ab00e708cc1928987057201cc5f790fb03123d9a039d00f03123d1a01ac4c1096212bc2618467005600bc1258b3b00ca035c077843307820814396873500160da45ab894f0006464441084ef00e603fc01a87be840b03bc2e881430006151c13541cd97de43ea017c1cd0056092c21e8d8d066600ba0a0d3d7040900be39b82331c52135c2ec86dd0986130423386050c1209fc0a986f50eee188c22781411afe122458d802d005e081c3b887b48c0b1cfc26b86dd00ae181c2ce84a9148e42a47aa90c110a643220e6c02b066600ac1258e2909ae174426184c10c0a13ac422868d089e050425a8b1b005a073401f8525072a1272302ce2900ae181452391908c630ccc015462f908a1a340a0844f0d56501c25a46178c2e210c4224617886603bc07980eb082e00ac031806504961744417808704d61b3c13083550ede1892277c5d905060b44277461189ae356c04c44078006101a303c08f0caa4c5c0a9460589ae015c26184c100d212bc254803f0a4a12742cec7030b39101e38087070e82101c24c42f795320d6c14f8c0c85cf0bdc66342b996a22d9c5498b8105722cfa15dc0c116c60b9c4ab859705750c8e290935c82ff10ac20e8322813b290c50e8a1f0cf22e4409c809d113a225c3cb87e702a247445b6416182fe291204ec09d1282058455f4087a62e09ac6b280870bf32e949ea4087810e105a2f4c347051d179e3a786a28bcb215473a45d385523302101c20304cd17360d291f511f517062e5918887430e84967446b832a16821d7c4a1191215d41d78c15082d066637e87030cba066222dc8af08b50bde617829f1a25035623582f701a913be42286530c890ef628581a6846b07140de819e81d3177c2f08b6901d20d8461e41c38bc221b20d5c4ef046a05ec0e1874b077a31d40d58d1482c7058c49645bb819a2252095c003081604ac3fb41939532064c2cb9202846b332460c8235198d14ee393853a8b730f042754199860a21120cac199032a013a2dbc1d505bd16d631f8306891312242b88567224516be5c18a931702289c2818b508b43004441c40319eea00c47a3459d8cb61bf420388448063060c01845998e5e1cdc39d87408b23331c5d78b7e8b1717342e945899c6e175c3ad858780321e8c21a457d876a22dc68b455b87c6145a2acc74f1cba1d3c350455781064a522aac0870b21153e9c286188a7f333463d830d160113be666817b1a2d137e85290a30dd6427a259c01902e911de3208312802f079400b43cf811a0f3a20dc19d25290b2e1658b4f15220c545b94411998e2a2c68a4405979218bc5f341df83d2077c50643e38922123c17043dd95e62d8455b43bd95f6234c42e4353977a1fbc1a943958cb619ac2ae436396f233041ad8ca0864315b49e2919a86270b6c9ee82e085e715b42d0820685cf22fc4b08af106b62b82060c61101810af600c843484e3178c132423f82120b3a11ec1e3103d08de097893c846b1784510403180621ffc1b141d589de295c16741c3903e0e345678d3a8183030464e835f19e5064e88e8e05206905ce6558ccd06b62e12098c13105e6336c1af8c9682b3329c664835d1a3504c6179836106b632ba074c5e10bbe2d02060c61116e501de0e183e2805701bc015806d86f60dd400c85c9005636e403693a300ae01bc0778e3f01721cfc00c80d71c9208e430b402b80ee01b403780ed274607040c98131092a01bc060937501820af403b806d00de03b49d181c1032604c4029803d00ae03bc00c8d5d0aae12dc4618477046e00ac11e40c180de01b400c82bd274600f403b80ed01824db402b81c1032604c425b830901de357411a823c818301dc03693a300a601bc07681c1032604c402b80e9072a1c9c82e407780da0c4c03b938905c101de0b9806d00de03b403b8313274607049b6830900da01bc07793a300ae2c640ac8019007a357404880ad27123a2423b89b7064e32dc0ea9463018107560ea8b2d179a15545e9417380da01bc077807706264e8c02b8b1900a6)))) (q (q (q (ReplayFast.packedGroup 6 0x92c01884c309820694091889f106217ac1b490ef1b6e1f1c03581f30cbe12c4204804f0ff2141a091c039005e2d640d284671c22166426b82b91b2e0da455981b50f8e1a740e281bd0f12197c24e93470a25011e2f5872a806300bc01c8e1106662d941cf802f00722d6419984c1034a119c1258e110b3208cc26b803105a61204247865f0246069c27187c7045a233c1e08d97130d00c6017826b00722d6419984c1034a119c1258e2911e600c42e58bcb070a0da44a54031805e0ccc5b2803911e6092c2e78b5905be13bc708859900620a441399172806300bc01c833316ca187c5ac88f30496173c16f84ef04d61d0c7148599065e0c94119830904ce0d2c0238339058a058c11a822d03ae06d41dd8d97089e0734298886310be207441483d907ba2fbc746803117fe04fc52441a587b64c9201cc02b034a024458c803900f638a40b78812834b00e41bb837b1c52359201cc1a5087a10d430a86130c62135c0378a470496014c02b84c106d200e20d2c1a50c6235ac26b802f086a0e9c3e38e3b06d213022ccc5d7005d06966b582fd09ae00bc21a86150c26173c2ea86311c764c5c2608599034a1d022ccc06f0496044426b82d1007e4c9409185bb00ae105a2c5ca49142e326453943fd967e289c14e8b66869b015c99242558e2a105c0e281bd039618b41fe41a584d60b7c46d834d04a906561b483e880eb01d47ac412983da06940928129032906b60d68cca8b0b126c8bd889d0f2e05446a481d916cd028638f80a08aef3304680829f1851158e5c0842716fd149e3e98bfe8a47006404445118aee00ba283c33310b6204a277c3331026130424e93b50952163a275c29f186913a608482de89b700644cb44cf8dde1fac86c4351a1a61bb486a419586a20652089c45d022512d6856911d0c02447a1dec709077912965c0829f167d07360e6900e894713fc5a94491832612d21c2c89b09b60e12244d3d904dd121e46790c2848f15a4123446d890e11b2183c4870912078452f40d589ae18fc06a83068913121c2368aea83ab39440ea8b7e8907086498b446d83d2247a235c50d0fca1f8c25484e885f70bec9cd445190aa2a42227ccc7183a29ba17dd3bd0d1109ce0e28526848b0bec0bf4241848a09041394245a18a3fd4122908e88770c14118441d95c62bf41548a16881b0a7461643f7a7ce0c4a1f3c507150d0f3e5e082e0877b1744383845083fb0b34308412b919204aa0ccc1fd03310a061938280875f0ba4241407380b201ca1b4c5f30b710d9e056846c85fb0c9401542f58e9219f2160c7450dbd08be0fe822e85770c54252428d92de186a13fc20105f908ee215878684530dc417a40718aea01c2103c7590e1908161bb858a83bf293452c41d583ca077a0d5c2190ad5064e393859883130afc16085d90dea0be20bfc68f0f79056653982a91a3104aea018d16820331345b340eb8aee06a41de40e98a224302060ca75199a0aa468d40899ad600ba043c2a916cd01ce1448228806b086c3ba402f80560cbc043806300ca01cc16b802f015a07b4155402f80e6000c1698631010e191c1258035005e16fc18480c104d203bc0738e31284e0ebc41286090fba2d8c074808914ee107417b8cbe810f021c039824b006a00bc318832502221824251803d04d217a410340c180e600bc2514087805e00d40398111010e128a044c0c1256e2d8a043c4d7007a10dc2dd83ae80e7021c03983250c62092c01a802f0112040400183e70222128439f87310e521cdc095892501d616da088c0151e6103ae1f3803f025a1f3c034805308d64a1490a8b1b097d022601784a1010e01cc39f87310e520c9404482df01d609ac69480ad18920752075c269087a07b40b14089800618c421e81650dc6102a043c0730e7e021c6ca800300c603b411d82bb05bd021e043826b00e60c943188035005e022416f80eb0c6204060a9860881d7128439f87290e6e096c14688e503aa06ec4834089805e01cc60a808700060cbc1928631049608cc01a82d1024602240318c8f19b208142614089807e1cc403485a10fa2119c66c88a9092216bc3ee827f02b2064c0c48bef02fe3d9a043c26b00e60c9401a802f0b7e128404382df087a019403180f301d61f1413088e4810f09ac20c80030e7e0cbc1928631061200fc21e806301e603ac05e8c910c4a081404481530a460a0c2488c8712b206aa039c0730c62092c01a802f05ca0404148808707ce0cbc19282070c11021e043843c820300bc1728073064a18c401a810100ca018c1b482df0982130c1b382df280e24fc135811107ee127425a872f0a4d0aee04882ba86d30404125802f05ca01cc01a808781d603bc0318b3b00ca0b7c13585b30a8e10cc1358087082e0d34425410180e60cbc192843d1b2a00bc2508631006a0c2416f826b056604043048a1f143a290c09c8b6d17224caa1b3c09101da0aee07386ab00f60422080c8e304b601a400a82ce813b43f45f7901080e7000c168832f0c62092c01a85bf013a2cec031810110760f9c26184670922049c355899700e5040659d80ef01d60404135409d807e18c401a802f0b7e01a44718051087a105404e812d0985027601f8069065e0c9431883091b2a1684233849100e61f743048a79095a165c04e412ba62e04aa15acd0315ea330464c8c708523) (ReplayFast.packedGroup 6 0xcc42787af0f6e1ecc40d877f10f21b2c6b581e71fad001e7cf82a51efe3f541248fb716323f5c30d838b00d63efc1fa8c9b10ee21f440d87b9000e0822124c01904920bdc1118fc485ef0a9417b8f7f1faa17ec17c8fd70c2a3e7c4278bef0f62119c3b6830f0496317c76584c2861f119c1528fd51efe159c2fd8f870b02167c34b84c285f33dfc12985a90b4e3e246f48fbe85ef023c7cf42a59faa08447bf427f9dbe3f42124ca471e7d090e7db83d31fa9088e1eb8fd48423090c7cf41e7871617147df41d383a21cfc20b4195832a1d020e6c019007207340184053948e3654028805311b9073639681cc80bb083405c82cd00b2017446e41cd8e7e187a0dac7df0981011e023861e83331b04278897081ff226c07f418da32a09fc2b5418989be133c1a8417f99060c3466d4049833a1c4a002d16f047602440bf8049000a119c261863105b505fe01582d726c602e20b9ca4700aa09ca0b7c47d098504be01993de823f1b0c0ec815b0a02122a081d2ed115101e631481d2802f005c03c835b00de2b8a03ccad700df08440b9858900de0c2403c801703b200ac199920303ce0c9424d835b0576201c1c6821102e62a6417b816f0c42294c106815e80f301bc0158325070a0be454c406f842205cc18c80790bae2a6408182f9033206d4962806e820708440b980790bae2a6418c920303ce005c001835b0636047c650866f0b2e05fc508810305c20b6c08a812f067616140c482f682ff08440b980790bae2a6418c92030b2e0c6c0bf411f8632480c18d821102e601e42eb8a99023e2844231817f8492073208fc01702360c64901831b06b608440b980790bae2a640ec810306760aa417b8a5302be083410c833d0935040e10881730ba217640018133027205fc24d40798632480c0f3801703b208440b980790c8e19b433783630236239c3e4849b020606341ad831b230a328c0d583810d2a465408f82d515320bdc7d185910e4617fc326418d80f2005c18c9203042205cc337836303ce046c0ec8c9302b6164427e8aa310c21e6c340818c83cf1d341c28a9882070c640818a11002e08440b9866f06c6046c901866d0c8e0764001837903ce0d6c3a88223230a2a64651875b0f4e1a548ca81470ad602ec08f82bf0d9a2e3c330849083cf0c640818017042205cc33783630236191c90181d9070a2a64231874d230a330c8ca82d51f4101e61088173057a4fdc0f380790055092618c9203002e0d6c1528249182e08342b58ca2839b0c64901874d002e076424d82f9039a201c44c917a80f3000c170807905b609d4082826d01060eb4355821b1675079e170855704e901e600182e1043e0b6c13a81050d5500862ec85d11201005e00b8b83063200845138a93002e2e0c5b381e300322a643aa8309064e0ccc5a88a1102724a940e6401796ce0084513801915322a4c00b8b7e8043035c01083850879008610881731c6e0f645b38a99042205cc1c18a11061e480c03c82a903ce165c01043d988562a62010c021070f0c6c549430f866623dc3328333061d0e0e5b38383062e2a4a1c1c23316ce2a64154875516b608440b983871012220c1c1920308c601e4215860e8707166c2158387055210945bb87590cca2024441880b100215443058b3f0b7e104c65b886907be13b42688b7c8493078c3aa859b0492073218cc21102e623dc10881730cca0c3e00185d90ba210c203cc6970e3e1d542fd830f1422118c18c86a700f20e1a187c5e1167e177c5bb931704322d441878387100e22641424017884e193400b82a51421005e18d8757002e1934306849b053e2dec19281ab167d0be624d82f90706480c3a68139128e2d9c0ec821102e616449258363175a13b4006852c85f30e0c90181990a0629620ccc523005608440b985d715320e0c9018273150606642cb82f8870708440b980030cca16441c188eb20e60ffc2ec85d10fbe176433284dd152e00ba1c1c21102e619941c18cc315c604ec1c28a9911be0ef61849126870708440b987590cca12dc1c185d7250e00bc46f439f8eb2175c3e14385842216240b942f98b221d3c10881730006055c571801709360c9493782db020a0e1409782f91832178471785bf057a020c1f74385864a01944ba4211842251ec5b3421186c20842141c03f05050c862ff832086ef092c01543698d860d7c3314077800621d403b434b8696142c1b4434b82ca2eb41a5436982ca0d2e47b84c282cb059401585d701d600bc126805503320ce646c806882cb175c01580eb005e000c05681650816389c1de86e2852310644cb86f91b1903ae075833904ea15e42498290867309d466992ac858b4fdc49840eb81d64a1a0a0d10b201e43ec2b78140857b1c9c25340eb963203aa148c0af076d06d652c8c19199633240da8ae284e70934015423b846600aa116c5f70826226c149416f855210ac0b741f3841a4c5a0ebc6470ab107361528317071906d605a85e1054208ea0d2c82d19e905be0f08751063635cc3c2416383ca1bec0a8413f97fe0c3455b400b8016331c0f18afa801707ac49c400580162fbc00241238e521c4203ec01925f901ae15e8432806300c4134802f00722d6470883251c52291c6ca824b00a6014402b8d2911ba08b4409816f0cbe01f2018c02f00722d6470885cf065e0ccc11984d71c52)) (q (ReplayFast.packedGroup 6 0x1d7c1998685017a02ec12681d3a73207464b58e290621070e60388631132070c3518c0f0c8e30a40968ab724de4d445ff41c38cf219dc5ff9311185505be00c816f14ea175c0dfc75b0a9d05be1be801902ea39a43ab81eb06c20d745138a53142e3a54431816f064a0ccc52482bb02c105be50b84d7049a38a402a935913021af4524416197fa29ca08ec0050952084a07ac4e90c49030e001868b0e3a2b4c5aa82210cce196436b404d84b60a4c147821b0e62308402683568173175c16240998d0a24ea03ed38d067e229408a87f1055e0b7203dc62908e61ba2036c3730385009e03e843c800b01ec6b58004802702645c88450800b004c0028027023a10f2013c07b00262314002873f0e5a12240e98619086d004e00280ef00f635ac13a400580f607440df80c3002603d458c8005004e08cc39f8e0900da136c8b88db123464942036c0c300f611fc249848d08ce37447838eff1e12366c0f88efc8027004c1ba837b0e7e009c396861f143a0de450f8139018601ec05c820d0e6a074453e848d092609341848089118a1c2c20a8161229e4d5a013c01306ea01b405c820d03a2009a08ec07b16322442061d2f700f5004e00980c31c9d004e6dc820b1b0a00dc03d80b90ae239242c0823904121ed443882111c824f2c716862b023a194423c8e451cb239340fa80131c7904761058d85023a11e47228697042205bc720411d8d2e082c6c280b91b72392411c803704121ebc3ed82111c824f2c7168e211c4618ac07c807b08fe1ed443887b90b0215c40fb837b06ea13dc0e793ad0dba0d7c64c89b318361ea408e82511c25084605c8db91c9208e41058d85006e08243db878d0f5e20dc03d862908e620f4439918d0dba131427c81770a2a3912105d16f00f5030e9d3807b817201ec106827280f7030c00c802f00f609d2061c73f0e5a01ec13a80c3005d01ee048800500f5080e37f87050609009e0ba9173004d06960d291e283ff0c9c46141e78b86150434e40158c52383a009c30b090a0edc009801509c1076e2b68b4c838f142c284845e8243006409041b5800a1b4a0cfc005054505ae0b581c682d311b4183401b8032006a0a2c51b05e904be0018352814707b4051412180360892087c1ff0a8d04160ff833081bf0ccc47b40db8032036a06ec019015a036e13a801b04d5034e45d82310502029409040c59912509c23082308187187c01c8618817b0ccc408409f864a0b8416c82270d7a1fec3398543197209d204ec06b0c35026e00c8d96813307640ed81dd1429006e00d8d6b01360a2c04c409b8036031c14a83770056006c12e809b03fe0b8416d81050c49006e2d9801b017a0274633802f0ab502760158233018a4dd405e801b0136019403182db05c225d4061828322de119c04f88cf002e0272062c0bd0b6614442ed40c383fe09844a940bd8bb2006c04d85b303fe00ac6b5806500c600bc04c897505c20b6c11b8261048a0fda011c1930369006e0b2801b018e0dec0f681ff04d209740158625017a043a00dc01b0b66082c13480d2803703141dc826903da026c2d984c30976006c06d80dd0046030c046802f0b9a03d446f8857094201ac235841681bb07fc06287f7005609a40f685b30c4a099c155810508ad03162d98013007e0d9c133401b83da006c06281450405036e13481ed0b6614342e6409b8b6615d404d85da813f07fc9be93d512f9026e2d981ff01360e5432b84c281371c0c37e83051ad602660178272802300443aa874b1a350046664874719990026992819e800f17cc207808f0be6103c1e084c10be6103c2c68d428003000404c8fc48003000479f80ef000e15847dd40079faa00241e98fb680033f5404d8fd7000e00447df843d00d600ac200823300023eea008c09b1fae00447bf409b80123edc0038daf1f3e3dfc152802f1faa02647e283d31f76023c0b4824d18be0fe42578bef08ce0a5c21e93db0a4a325204cc00904463eda004c00700123cfc9ed8fc500123cfc58c8fd701323efc7ea85ff0082001c97b802907aa3eec02b8e8908fe25f47e88fcd098e343a04ccfd500123cfc0208daf24a215042a1854923820f547dd80571d3a02644178f1d022100267bf80411faa002411982391aba3e1a004c09b1f8a00247df8fd51efe159c06f8f9e801301046b58fd704fe3f547bf82111faa026c7e285ff1efe00cc0208b4907aa094c3d787b70f663eec29e85a90b4a168c3dd88370efe20d443c80571f12171c0ff808d0dce00b407b80090762150424c869d093e3f3422584f5077d002629e853908ce11fc7e683f3077e11241fa849f09f213c4264842f18be027c06d80dd1f0e0024114821681373dfc01980911faa159c0038d6b1fae08ec5a487af0f6e1ecc40d877f10f2090c0f38fbf1f764bdc54e8001086e100c9cf8543008209bc44d808d08fe4df4088880f04cd00062bf8f7f16921ecc43c87d50f6e1dfc3d787690066001c06b812f013600047cf8f890012180470682b10b96171c57e940d07ea0e6a121cf7f1ad63f5c008c23b16921ecc43c87b70efe1ebc40d80331faa159c2e24007800e015402b8fbb0486014400880191ad63f5c7cf8cbd22e63b7c7e891a90d023cfc16681ef1f5a1bc4124c42314e9001e0038fbb0486010400c8068800f3f547bf85671f3e001c1248f3f1f6e) (ReplayFast.packedGroup 6 0x1c0d6800b009605d42659311002d002e00382fb0042002c1738cc91832178400e8ccd15c626b40d6817501b602ac0528a832396165c9a885bf18c60fbc33a81d70579007600382fb004206b40ba801d05ce002c0148c1919920dcc2f0807d16ce0994431889910be2b8c4d6851b0e8a472c2cb82c122f619d413a808318c602ac1f7409f9a160a7c615407d800e037417d407181ba1292025c00728c1007600382fb00522b8c0ba80dd16ce076436e82e51912128400d85bf004206b43a280db012202ac025801d02d6324c037811f115a15dc2768101024e11541f0816d0ef601c432481708097029431240298dba001c17d8021035a0b9c06e8029053e2bf418d852a80532adca178b3e801f16fc2234007803202cc227800715c6296460c80b5013e05d42148f2f26a20244631800f07fa0c941f18a86801f0064059844f0e9e001c52c933d10c61e4c2148ae30a36078460c80b506e6003c661813b02f2053a007c0070152003c6628cbf02ee0064059844f0e9e008452c933d10be1fc4571842926a2318c2fd802902ea054c0a380992696092408583c1064a2dc436c87c700f9003e00c800714b2113c60c80b501662b8c797809501261d3c010933d10be21242148373135e26ac04f846702ea054c0ae942909e61e7409a8137001e209c4208099099a09241df804b250102a600c80b3089e1d3c003802114b24cf442f884910522b8c214935118c630640ba815307ea06945b0806b19860eec46085372696092421f87a11989001e00c844f003202cc0548007017a175c12485bf02ea078c18d809f00424a0c0b783fd085204b4529835d0d86162c287864724dd02f600c817501660c6c2fd80290042054c9c0861b0132113c20c8249250639a41fe835d04ea02bc041935107de3162003c019015202cc18d80070c3623b4227841902de0922003c019015202cc18d809f0bf600a42eb8249017a0d841fe816716421f1c227816f0832365c708800706ae03fc13483e6817b00642eb82490b7e113c059875101520c6c0f183891016219c0108199269e02f436c858a817b103453640b3804212e204fc09f15c6027c00c80a9956e0a7450b409f8152006405980c5013e306405a80211996108c3a2822b03c205d408c80bd064a087c0698cc30d360c942fd8029003204fc91b8221264a089c3e3413f84ea10440488f2e81a7008405481e1003202cc062809f199608ac2118745023202f40ba8325043e17ec014814701a5046600c8175004202cc05480c5013e332c2fd80290cf219dc6318cc3028e0c9410f80d38ad62dc411087c7148e09d204fc42303c200840ba829d02c230a432580d30cf22ffc192809f043e4c92069c74b06361a6c6158fe506d604e41ae8bff064a4b5c60640c5815202cc21181e10032008433a80c5053a05843a58c290636192c34d8fe5185604e434a8bfe818b02a433a80b3084607840108ccb04561d1442880bd9996251c2038c62816705d40108153013102a6010801914e629a452c831b03c605d40a98a6f013229d498f835d0a0a303c5298a490cee0c9496b8a6a8133175c498407d96ce01bc6498a8100bf4f0c95f402180be05d404c82fb01ba2d9c664833300fa0934031806500421d0c39287290eb233341739469015216fc00d831f025e324a054cae3041a2d9c0ec80d7015212dc6618c5f0d4a32fc3e0883a81532d9c0ec91d710c21e6c42f87cd021617844d78cc10766145c17f84b5036606bc09a813707560a1c0fc8880804305d404c82fb00be0ccc0328063049a2b8c06e8b6703b226b401080a9199a031433480d31982088408d8c630272053c3c9886304ca0b9a04cc005003205d402f8333049a26b405e9399013207441f2405f800a05d4199807d053e00a402f80b30032026405e824d03a60f92059c2fb01ba2e0202fc07d053a0a7c02f8afd0032285a02fc00500fa0a74059836103ba05d414f80290666017c9cd875f0d0a026405e8619049a14cc32388bb07ca16fc11086bb14920c34287405f80fa02cc1b081dd02ea0a7c19986970466006408c8f25100e202c40187e90fe204fc63b81390296329c06d8e6d2002063c83d826921c2017c70690de831f0dcc127827b1902302c0db414b86e6056c95f827904f60bc439081b6827f0ccc345814b027e329a08cc07d02ea0064059833302320b9a0a5c333018504fe3f8815b257e377c361827b05664c248ca851f1a15046614f830d18ee07741b9851b09fe48c442f88610fe21e6c08c811502961af4653815b279e4afa08cc4ff03ba1b941fd8d0f0db2329a059c07d053e00a414e817501664e6c1cf8a74816700a400c81191a3501f60ba8627183202cc17d8c310eaa2adc06e8333167e30bca3486c50386217c430837f027e1fc43cd807d186a04663ac802080fb078c27f818f022a046408d86bd18523034334807d0956377c2b493ba831f063c1fd8c2d0db23032010c33301be199401041c3800a189c1be8e6901ba2cfc00b9283186a1d6406f81570d9e17442ec892a82eb12cc2e440b38c4e070c0ba80bd000a189c342830901661d7c9c784410f8e04fc11092368387006451d8419083e327c2f58c2682eb006451d837d089e00641be816f0846175c9c28df282df39a4002816f053a1d5c0f5837d003205d426b836106ba0ff460681c31866))) (q (q (ReplayFast.packedGroup 6 0x30404380290056001c199841d018a29245398a5903720d840be8803041a4c5c0548094818b01bc006802b005210741998093018a036466484ad01790366037802b0052107419982a90133140c66540959492294c5398a7114ce19e41914093801a0bf4014400d8056001c91e806f0216003408c8017000e038c0904013864a06aa006c11f0832046408585fb000e004c071800c802701bc2fd8119023e106400980170056001c0498afb193231d4241806a8127047c20c806f0232005c00385ed0bf604ec73b88f911fa2b5c13880991601004e00b8013005608cc003827715c62d9c4d589af1926296466382ad06de056c540851b0e9e49543eb83290126036404a81170ee604dc0bc411f80de046400b810b000e17b42fd802b0c3e23043a18727024e04bc09f89470242047c09a8cc6827f0c949594135802e004c92a813b026a29d46668b01085239da09dca9316ce0c6c733413590d6203402f8c9303722b5a02fc8610f36217c3f8805f032104be4eb89d9195234745c182711a29049e01580070bda23040378119002e042c2df923d128e04840938e67023e3452093cb671926333418f8cc6823f1794733858b100e1e4c08f4121928e004ca3a801d1cea162c403880b0f26219c9a7811f95f6060463a4119800e17b494881c50232384455241198056001c4638615017f173c2ea85ed05d2096c9489181038a08742ae80bf0c7a0d62085c02b000e0ccc05bc00505d21a1405b875f0bda1ae422087c7043a0932080c0c5149103fe0ee8ae281eb00ac003832d04321a2c44792b300ca00a2037c0070fea001c015832f111a01ba069c66d0ab9013606382e9009901b663b817d1a31019606382e926060864032400b800e00a4063802b05d2002c9818219111e019629a825d0c49002e00580b3005200ac00387f50e66098c03e8065061a31dc62c8b512456109c63880d324ea093c00d80df00d9034e334885680cb001c01587f50e6601f41318cc915061d4c74a885f10c21e6c43f806480fb231c9498e7d0241019600387f518c626bc5b38263005609dc649806524ea2fac2ee81450a7d0196127801b01be01f2005c029000e002c57d8afd084e02cc014800700ca2cec718824f04b6055c1d2406586fe0df457d8afd084e02cc54980290056001c10d8219128e034c93a8beb0e6217c473e93490bb6019409785ab15ae024454040d38056001c127801b04b6037c1d240cb9992318c3108cca81670374014c0290056001c037cb290eba4ec48ac8391043608741c781bd18a209d425083d1067100a600380290be2097c471806e8053001c015802906960ba4126821b00de09744c082e1284e02ae0b98274813f235c1e7406f948e09aa014c007015200ac003923d010e00a4529815b14e229643aa841d013e01bc0098a49061a0e2440382ef0f260acc0558151083a045408d82dd0cd2012a055c58b14b100a620e8029199202cc062830d015502ce015923d000d00a60158007247a0aa420e806f01561ccc059842b0051031663182a918ed02ce0028697005608cc00386dd01be28f433287590bb206a401283130856188c1cc8e9b028102ae043841d03c2001c0558cc918ee04e4059880b1e4a346c1d0806f194e39b473a814d1a32045451e40b38f2e02ca05ecc991a3102ce6ff841c81570aa4631841d02720aa48938cc68153096c0658c5104d5027e0158007027204ec52481ab14d5021e5c08087144d01f66498b67198e160c666406d98b22d4463a858318f50036539800d1a29012e68085d314d100d601a839c8053331c6668c93002e2d9c00e815b0b060da49309270804314bc430887f0f36217c3f8801719261b0c0ad83690b06377c0c8915f23d60adc12b8b9b273900760858cc6801b2e0c6548d1d13b2275c964400b8fea2b8a003c0070b12002a003c01d000e002c00c8a75186a0a645f04007800e002c0068b27001600645378bdb053230ba006c0070016006400e81ef147207544498021001a00a4025834110c6083c5138299167d012e005801914920a645ff40298016006455b8299142d00363a48b2f154e2ec4006820e8043002c00c8a7317be0a64619401d800e2c9c005c007003a002c4ea89d114e209f45ee80211a36224c9d8832f165234643a187270e4a075457e8d131702083c43185e30576329c5aa8c768043002c00e8a7104fa2f743ae800680170074003800b14760a9c5d180210eba30d2010c00b003a28ec1538ba3000e224c9d8832f165230cc3938ab7185e0e3c59f820f085a06ec42f93510fe22ffc1cb8303055e3032005c01d05420a6c5188021144e232c003833514de285c53993b10eba0cbc3938a75071e002c10781bb1492217c18183970fe20acc6ef8a5280432ca4003401d800e4d84015400b84ca218c44c85e110ce217c27f851b0e9a0c543f6867902721b1c8bd939522da01b40b185810b2a1afc0fd400782ea008400381ad05f6002c3a8804b063600a404f8677027600742bb80dd094a036c16380a50c8e01c2014c007005215dc00ec01d000e0bec0ba866f01b60294038c005000606d407380ed01e900a6005804b0042001c0d6831b0ea20bec014807d02720374252924b05cd00a6005800705f600a4038407d8016001c2934029800e00a427e82e6803b002c00e800709d6346a014c1770042) (ReplayFast.packedGroup 6 0x4c3498b8a8027031461480dd06fa2564026923d0026025c02f837d01960c34251817e81970524586405f818a1d5492a921d10be21843cd887f00be240c5868acb152a2b640a285fd1575017e430887f06fa0c340bf8b5318b6017c55d4097812e2c22009c0dd06fa256491e9491100e1e4c0658e671612004c63e40cb81ba0faa02fc5bf00bd031666087f5185103063c58f94800b001411f40bd800a065205dc005025100c60028030816f001412a40b3800a0352054c00511b9028e00284d281430014084409d800a028a04dc00508c902660028142812b00143a04093800a08ba048c005074d021e00283e480fb001478e406f800a1102036c0051a9d0196002839880a700140e0404f800a19ea025c005017500a6002804e804b04ac0e44021800a1554133401d83c20392009c1e311fd00463708404801b026c4cb400b83ca07645bf4009910e165c21380a0800f0024037802b000e003466540078016001c015806f0012331c008923d18c500469a88ae280170024005806f000e10649458a590852331a004c0070022002c01580130432460428e81bd038a17b406784830032027413480088027001c005801d0e4a24948ac80110bda004c471801905d2260417082d90c720444167401d800a001c00885ed0026238c00c802b05d2187c9209325116208743e383a705c1004e002801106ee001c005917311de0ba43e788e10032014a008c011005601bc00580b301ba056420e81e3061200740258325025a040409c81550f221e5c3f3889d00250076015806f0016004405980dd083a05643a881e306120c9408081390cf205547f287910f2e191c32587e7113a0224060801304ea1c4c041841a80272db49bc83c4802300ac006c333001600ac00380b70165002e0378029003a004407a8b5118c631ec00580131e49002e00680190612002a009c80b10ce007400880f5001a006463b806f18c61b1463a401180420074043800d003201bc0148011000e004c012836f00da07640ad806518c631ec63c934318e61b0c0dc851f0cee202c40181b7272a1fc40d84065804201bc00680190052021c00e8013004a01b40ec80110056001c24182191676177403e87f10fe6200c0488ccb07120c24447806481230dbc0488ccd197e330c36185210cee21ba048c31b1ce901f600680070056086459d87371c62093c012806f003200a4043801d0042004c036815b06860acc192830080db0044015800717022d9c5c28b5117062dec0f18483063639d428f867716ee4d74401402580260084043800d00de00ac0038025043238c412d8c93195209646514025803a00340158007009a3162009c01d001a00ac0038025009a00ac003801318b10096048806f0042009400e8087001a006401480110056001c0368b6703c60e245a88803043229fc3f883451c6101b6048806f0042009400e800d00da01f2048c01d005200ac003801318f501f600e806f0056001c0098c6280db00ac0038f251016200c43387f1257e093c718821918f2083c63a40258056001c18481ab0e65008600e800d003201bc01480110056001c5498afd15c62b24580836d0906086407a8af31c622bfc29085df049e096c56b86c3257e1fc43f9880310de3c9433b830903562bda00ec06f001a007454980ff00522c0447e8ae300322bf404380110056001c13b804d15ae009457f8333001652444058803100a1e7c010887f0e3e051457d402580322bf41718679147e0084401949080431fc400392bf049e498c93a8af30bba507a00ec371001a006403780290022001c0128b67199a00740498ccb041a19e498b8e31167632fc127825b0bba14847888c92803b01bc5b381d900523334006801919920044015800704ee1a5c03e8cc7003a2a0c0104025800e009412f802b001a0c3400c806f005200440f180870712201c3f4879300da04e4174833301222cec106821d05d622ec15982dd022a3522048c0190bee2e9c1264025861a003400c806f005200440f180870712201c3f480071c62083417582b3005649d42f885f500da0ba445d8024810f0034037802b000e013400b406d861a078c006801900de00a400880070712201c40188990fe201b498b8e311676093c12d85dd010e19e4048809516b6507c5bb409580324afc1428ca6812300641428d1a810f2e0c68e92bf195101b6186800d0272006403780290022078c1c488070fd2201443f880b0f3e200c106817d05d60bc45c18d1d05661c7c4ec8007018e09dc0818ca9028a3452014c00d00de00ac00382e9009a005c0148beb02be036c127801b041a086c04886ab01be01b45498b6702fa2e0a036c2e3128e00640368afd15c62bfc56b80ff292219e40ad88071016200c04387e90f3e1fc4099813d05da062c9478af70566045457c84590c6901b617189470032076409c809302fa01b4654815b010d024e1718019019501b6a48806c810f201c40187e90fe20d24178402980de001c015800d009a005c5f5815f01b6006c10c809101be251c62c8b5118c62b2463c815b03ba39d4405879f0b26062c276811b175a31c2006c06f005600340148325020201bc0438007001a0e8400b802b00520c941998093012a0aa42c5409580de00ac014841d066602f2049c06f001a00ac014841d0666332404c8a58810f024c006806f0022)) (q (ReplayFast.packedGroup 6 0x35c00b90f50086403200bc23b007243cc8048f63212600dc07d884f03b61ed443880168073010c1238f44803b001c8484017839e1d9c314807912fe0efa008c007212d002e0038f8a800b001401583090032135c005801712d618542ea85cf0c26064c025801d002202fc477834f00de11da00ec56b0442063200bc309003202aa005c00b098100460028615061200ac00c896b09ae02f40088e2900aa2604188400580161304184802b0032186c4b58e1116b2002c26b800502ce24941aa824d00aa0b2499287c700ee069c2c68f04800b0c24015801912d609ac015861b0b9e0c2400c896b11e6002c002824d00aa4c94714823504ce027c1a7400b8016006426b83090a8a154c2a689048017002c3af801909ae0014184828d0c2600742a0854b0d0e24040258017091e014200bc00b002e00e40d3401d8016006404b4017861200ac00c80348017006426b830912c50026005800916ce0e1c0058b7f00122d9c0038cb30d62158c00c8a268013002c00b8a2700322e0402980091525005e5bf800b003a014c184801716a2001c3a781e908524cf46f08a9310ca06f418e916501ca2cbc05a851d167d0076005800716fe1d3c214933d00e22a4a00bca9300160c5409c8b7f00161d3c6fd8009144e00645c0400b9526005c1848b7f000e002c5c0801d144a2d9a00ec00b17022dfc00b8b8306562d4409c83bc802f00745b38a9300162e045bf8007002e2d44186823d1016219c3624017802e00764498b82802f2e0c5498b7f000e2d9c00e817b14320c5c00b80c3165d00762b1800b801622340058b8306562d4454981390032289c1848b7f03d2001c9aa87910f2a1e4c3f3916510c610a499e801d23761c5c05a8b7705e207cc59f400b96fe0064513800716ce002c18486b08017016c0058b770bd64e3c5c1405b96fe2d9c00c8a27000e10a450c801700162ddc2f581e917061d7c49385bf040a2e142e785d51202191c04386690d760ed4229400b8032289c5bf8b670eae001c6d44009800e2dfc005800880a72e040038b7f1526002c18e8315110e2cbc5a885e1260a2cfa028c06b0976143436a80b6809f00e43af8586809b014420b404980960fa40514043806e010a023d0291f7a010e30187b70f1a1ebc41b883d0ce213e48c6401f9636291a008c24d00aa10ea002c34b000a012437f87050a16142407585990086037426b924f04ea020c057819d032e004400f80470a82152c2a6821501c21ab422688bd12d20b4c3488112808f007c02480eb0b3209d40cb819d015e09b404180050dfe037426b924f009a25a4054804704be013c1a3404781d61664024924f003e037402180050e0a153c070401f81d61664136800500921bfc38284ed0612010c32380dd249e007c023804d02a624c40258a7d148619d42f38acf113a219c294923103bd013604d8206808f007c07585990106037426b8275015e01240cb819b00a600b4136854b008e099a00fc04901d6166413a819d015e09b400286ff0e0a142c28480dd09ae097c02685410a9a17d404a82d308ba007a026c04901d6166406e800504da097c37f86ad0106135c13a80af032e066c029802d033a142c02681cb009f03c4069404d89ae014c02784bc80230124075859904ea066c057826d0106001406e820300ba2344144805f002101260758599024624c497083090086001432380dd09ae493c32e86650cda0b5c16982750106238405780490b6a0ebc50f8a7d148619e43a78169080e2872024c0eb0b32001416993d105ae238413681231262010c06e924f0cca012407093d508b629f45218a1d064a105c50f914f26a1012633686650cba017c02640438696001416b80050cca059406e81bf01ba10f400280eb04760a4407e80cf0c110016002834a806b4e6412640058172001454d80890e2500161998004803f0d3c3c7803480230a2404940058696001413a85d7011209d4002c0af0172012416f805b038e066c021801f01ba493c36e817701124fdc15e80eb014e09b42bd807f002223a4367800525a201cc0474011a49e007c021804905be016c06e80890612142c13680eb0af601fc05382bd27ee071c27684d70dba05dc4b480a900e608ec04780e10021023e6c684d704be4c5c2ae84390b1e023c02c407f8a9a245c19b405b80861c4c2eb808880b33fd47ca80e9219101260b280488087007c170819d024a04b416d86c907fe130a00fc0dd09ae0354021805b05c201fc0ce89810a76016400f405b8086035403f81bd038a037426b805b033a049416887cf0a7616ec059405b864e010c06a807f037a071406e84d705be068c15f85090a1600b402d810c808703540e581bd038a010c5ca81a303fe2a6a06ac0dd09ae059405380af0e2618fc054404785864f4201cc02b0072006435a896a807300e458c875f000e011a01cc01909ae17542e7875f00722402012d0bd1f2642ec85f80251fe5033e24084a9097d032e0778172817b006401c824c816f025405e84d907d213542c680b6818f1e0c44240b78a6e02da062c61d2351019603282dc812f135c3e3407183c2218c432879322ca05540d9801c809b041419b4013805630a4062837d0026013406380dd0262036c052807100bf19b432e834e802730a4062923d00262fac00d80df06fa0ad2009c0dd185248f4062837d0032) (q (ReplayFast.packedGroup 6 0x942d886150bd6007c00c84d71c52008c002804b1406002c004800717a1002e00d80110c2a00846b580190026135c2d8802b1c520fc42f585d50046012c014896b001600541108a03004a001400f80070da2257c5e88185276219a4165402988421462012cd6b003e006c0038a0e804301ac008401f8036007c0308272803f17ac010801f193e163400c8057264a175c26b801b0baa027c3e3401f804217ac2c6801900ae4c9426b801b003d0086015801b0499007e30a87c701220192000c0ad0001006e044802b1ad60732009c01300562134018400b803222c2004c57d07d500060158001061231840058009014a06d2005c30918c203b403180e701421aaa004c699000300ac00d808503fa0004125852317960024045826c801303b41008008800303bc003800b00020f1a00dc0011b2a03bc00d801d800e182200dc02b1b2a000407780ed003600740338e2500c6092c073882b01da00f40528523079a00a48d6826c803b00ac6ca80010caa17bc03180ef01da006c12580e7105611a429184b100fa043c136401b80c6296c126846900c2019c20980812879005e21e800a802b100c0244013806a00aa008c0070015003e02b804c801700447ca823b218a3fd401b8013001e004c854800b00223e54233847b21921ad425f80111f2a004c8548471218212a4304401380823c9c0208f35047600447ca8ff5274e432430187b510e21ebc41b90c50ace430400b807b091a430a005c00b274e43247fa857100223e548478041218a111434f87b510e201e479a90c0802300fc015801100264324031800322de42a400a87f7003611d4861819d280e02ea00dcff5005645bc854803b218a08cc00740159fea00fc0158013219245bc854803b218a08cc14190c108de003a009c2d70792002e00590a8802300fc034916f06c9002e7fa857300760ea4120800b005609cc63080550c124c942c683f900c23a7406b90c107ea00447aa8f1b20ee006c8638bef0ed6119c23790b9098643242de88ba8023067c0da400b8482002c7ca400f80263e5400780112191003e85480131f2a182402b8565001618c41698ff5210a427410480f90f5e073c41b8187001e430c523848f01da039c25f811d093e4ea486040138c120d3400a90c905ae125c16a801304e609dc4978608802b006400e86091fea423c10482730f6a0fe44388015218100761688ff5213a4214104862b0f6a21c4459802f218d004611d90a908f60ae2007cf5503064272005c00b1fea42a4007847121821a74304400f97de42a2005c6090b1a09ca004c62501ce0282000c00f01de4bdc0008045153a11fc92885430a9200240058c8f079245bc6b5802b04660034008801d226244948959137205a44e47e086290afe13ea00ec467000e005e86090c91fea010c7ca4011800e4312007c0090021002e0fe91bd005603bc005806307c100260048d6b0c36013c00c938125ee11fc00f84c0801302b497b847f153a35ac8b78045079205dc6c6843d000e0022005c4e709ca1cc4042883b07d900260c480588003002400092510a823a742a48543255a2c647448045274e186c02b801d118a03b471280e7013a12dc036801707c200e400787ab119d00267728001800212349438274800335ac8b781e70016003c0008f6b1f9606140d380088003007497b849f092a119c007800b274e4e7c0208057005623142a48051000200847a580251ef900067b78001004b061400440218466010c3148fd31e7a00cc01087af106e0efc22180f7098e00b4023808d04dd00864278f9c801f002c9d39145206e4bdc8b781e7003a119c7e7913f093e259a005c007273e152401592f7118a0074258805303ce2a7402b8041071625f48b793a70b7e003c2a18541079612dc00b805100123014005832f01ae0e4c46780750049002e9cf854900564bdc462801d0962014c04c87a501e64e9c2df800f22de2a742a1854100ae0f2c25b801704de008498b848306ee251c0054053a2de2a7497b88c500ae4e7c2a493a70b7e003c00e85430a820f2c25884b7002e00ac1198467000e16fc0604017819200ac02b80411dca01f404e882f07c2104c03387ab02a6121a007c017001e363200bc00d002e4bdc2468495003a0f0c9cf80410a9201440048007074501460f681a0803b4e7c2a08498802f106497b85bf0c36005c92885410a92150c022848d092a0034015801d093200e42d384b70bee054c7fc90d11f3200dc190401d9b1a003474e8057093200e403e882f096e17dc0a990bc802f005c97b849508ce4e9c003801d1ff63e6c86b823b0085007692885490a86150402292f7091a16fc9d385ff00a2007468d87ab00733a7420c803880a317fc92885411d3a152402285bf0dba111c02b8e251b1a47b41f0807c8073015c7128d8d00fa20bc033401d883200640628a750852345a00bd2f7083216fc00b92510a823a742a48543008a123423f93a700ae00ac24c8e25096e2314073807d01da020404e83e1105e08b40338ded0f56181c46790ca802f4bdc23f8017000e3d5a00bd2f708fe001c7fb800725ee11fc24690cb00664e9c97b846708fe125424680170bfe001c867823b05e5005e8198f691f9244f40639142802301140588b190105002e6b580cb25ee11fc00e939f0abe119c0208011001609cc11d805500d2) (ReplayFast.packedGroup 3 0x38001001a0024001804f0985000e002800d002e00541368013007a000c004804f0022002c00c84c1001e36dc44d4011800a32f2000c001002100660008026802f00040884015800238a2001c0030059004e0008d948023363400b40018002036a006c00504e9002e00680208013186c002cd6b000a106400f801c800b175c01085eb003e001420b81cb0022185400c84d7003617542e78023001200fc2dd8107120e2eac24b8900801300842f580110c2a006426b85cf0baa008c02580090036007c0028417019a1c541884009804217ac00f8005082e034400c8a46800b008400885d51ad6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31914 : (runProg 6 (evenMask 217) (s31914,get4 s31914 0) p31914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31914 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7227 u82 82) u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4716 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,Z5436,Z2004,Z2004⟩,⟨Z2872,Z6262,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R (R Z7490 u88 88) u94 94),(R u65 Z225 65)⟩,⟨Z1142,(R Z4898 u112 112),Z1142,Z1142⟩,⟨(R u108 Z2165 108),Z5636,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3036 63),(R Z6494 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u76 76),(R Z7698 u94 94),(R u65 Z434 65)⟩,⟨Z1389,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1389,Z1389⟩,⟨Z2367,(R (R Z5799 u38 38) u102 102),Z2367,Z2367⟩,⟨Z3211,Z6640,Z3211,Z3211⟩⟩,⟨⟨Z683,Z4440,Z683,Z683⟩,⟨Z1623,(R (R Z5162 u38 38) u102 102),Z1623,Z1623⟩,⟨(R u49 Z2598 49),Z6106,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7054 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7258 u82 82),(R u65 Z27 65)⟩,⟨Z952,(R Z4750 u76 76),Z952,Z952⟩,⟨Z2038,Z5461,Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u116 116),Z6322,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,(R (R (R Z7519 u88 88) u94 94) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1192,(R Z4922 u76 76),Z1192,Z1192⟩,⟨Z2203,(R (R Z5673 u38 38) u102 102),Z2203,Z2203⟩,⟨(R Z3092 u44 44),Z6536,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4144,Z7765,(R Z483 u26 26)⟩,⟨(R Z1416 u26 26),(R Z5054 u76 76),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5824 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6691 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,(R Z4498 u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5211,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6155,Z2700,Z2700⟩,⟨Z3458,(R Z7115 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3706,(R Z7307 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z981,Z4810,Z981,Z981⟩,⟨Z2084,Z5491,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z6378 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R Z7546 u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R Z4964 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R Z5718 u38 38) u102 102),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3127 63),Z6563,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4188,Z7839,(R u79 Z551 79)⟩,⟨Z1465,Z5094,Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z5879,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z6901 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4550,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5255,Z1808,Z1808⟩,⟨(R Z2774 u38 38),(R Z6194 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3510,Z7154,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7361,(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z4856,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,Z5597,Z2133,Z2133⟩,⟨Z3002,Z6434,Z3002,Z3002⟩⟩,⟨⟨(R Z375 u4 4),(R Z4052 u76 76),(R Z7641 u94 94),(R Z375 u4 4)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5001 u76 76),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2340,Z5741,Z2340,Z2340⟩,⟨Z3183,(R Z6591 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z643,Z4340,Z643,Z643⟩,⟨Z1516,(R Z5134 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6063,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6976,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),(R (R Z5284 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6226 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3559,(R Z7180 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7234 u82 82),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),Z4724,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2016,Z5442,Z2016,Z2016⟩,⟨Z2881,Z6278,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R (R Z7501 u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1167,(R Z4904 u76 76),Z1167,Z1167⟩,⟨Z2169,(R Z5643 u112 112),Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R Z6500 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),(R (R Z7715 u94 94) u116 116),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5038 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2384,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2384,Z2384⟩,⟨Z3220,Z6650,Z3220,Z3220⟩⟩,⟨⟨Z691,(R Z4454 u112 112),Z691,Z691⟩,⟨Z1629,Z5170,Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R Z6125 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7081,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7270 u82 82),(R u65 Z31 65)⟩,⟨Z964,(R Z4764 u112 112),Z964,Z964⟩,⟨(R u36 Z2048 36),(R (R Z5474 u38 38) u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),Z6342,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,Z3875,(R Z7524 u88 88),Z284⟩,⟨Z1202,(R (R Z4933 u76 76) u112 112),Z1202,Z1202⟩,⟨(R u108 Z2217 108),(R (R Z5678 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),Z6542,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4156 u38 38) u102 102),(R Z7795 u116 116),(R u90 Z502 90)⟩,⟨Z1425,Z5060,Z1425,Z1425⟩,⟨(R Z2475 u44 44),Z5835,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),Z6700,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4510,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1712,Z5219,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6160 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R Z7122 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7312 u88 88),Z88⟩,⟨(R Z995 u4 4),(R (R Z4829 u38 38) u102 102),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z2108,Z5497,Z2108,Z2108⟩,⟨Z2966,(R (R Z6390 u88 88) u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4014 u38 38) u102 102),(R Z7551 u88 88),(R u79 Z335 79)⟩,⟨Z1274,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1274,Z1274⟩,⟨Z2302,(R (R Z5722 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z6568,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4212,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,Z5100,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z5942 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4602 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5261,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6199 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R Z7160 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3763,(R Z7374 u116 116),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R (R Z4869 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2141,(R Z5604 u112 112),Z2141,Z2141⟩,⟨(R u90 Z3007 90),Z6442,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z383,(R Z4064 u76 76),Z7653,Z383⟩,⟨Z1356,(R Z5007 u76 76),Z1356,Z1356⟩,⟨Z2345,(R Z5747 u112 112),Z2345,Z2345⟩,⟨Z3192,Z6596,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z648 79),Z4360,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5140,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),Z6070,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7024 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4646,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z5297,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6234,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3575,(R (R Z7202 u82 82) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7244 u82 82) u94 94),(R u65 Z19 65)⟩,⟨Z934,(R Z4738 u76 76),Z934,Z934⟩,⟨Z2025,(R Z5450 u112 112),Z2025,Z2025⟩,⟨Z2885,Z6292,Z2885,Z2885⟩⟩,⟨⟨Z247,Z3848,(R Z7506 u88 88),Z247⟩,⟨(R Z1177 u88 88),(R Z4910 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2175 108),Z5651,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),(R Z6518 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),Z7750,(R u65 Z452 65)⟩,⟨Z1402,(R Z5044 u76 76),Z1402,Z1402⟩,⟨(R Z2397 u112 112),(R (R Z5810 u38 38) u102 102),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R Z3227 u94 94),(R Z6662 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5187 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u36 Z2655 36),Z6131,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3432,(R Z7086 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7279 u82 82),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4775 u38 38) u102 102),Z969,Z969⟩,⟨Z2066,(R (R Z5478 u38 38) u102 102),Z2066,Z2066⟩,⟨(R u49 Z2932 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z7530 u88 88),(R Z295 u102 102)⟩,⟨(R Z1208 u22 22),(R Z4953 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u108 Z2224 108),(R Z5694 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),Z6548,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4170,Z7819,(R Z507 u76 76)⟩,⟨(R u90 Z1433 90),Z5066,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2479 u44 44),Z5851,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6706 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4520 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5238 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z6167,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R Z7321 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1038,Z4838,Z1038,Z1038⟩,⟨Z2113,Z5506,Z2113,Z2113⟩,⟨(R Z2989 u26 26),Z6402,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4028,(R (R Z7561 u88 88) u116 116),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),(R Z4989 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2319,Z5729,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6576,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4244,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z5118 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6034 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6949 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4609 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1819 36),Z5266,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u86 Z2788 86),(R Z6206 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3543,Z7169,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3774,(R Z7380 u116 116),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z4873 u38 38) u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2145,(R (R Z5618 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u90 Z3011 90),Z6456,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z394,(R Z4077 u76 76),Z7674,Z394⟩,⟨Z1366,(R Z5011 u76 76),Z1366,Z1366⟩,⟨Z2351,Z5751,Z2351,Z2351⟩,⟨Z3197,Z6608,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4422,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5145,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6088,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R Z7039 u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z792 79),(R Z4694 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1922 u102 102),(R Z5307 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R (R Z7206 u82 82) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨Z948,(R Z4743 u76 76),Z948,Z948⟩,⟨Z2030,(R (R Z5455 u38 38) u102 102),Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u116 116),Z6312,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R (R Z7512 u88 88) u94 94),(R Z269 u38 38)⟩,⟨Z1188,(R (R Z4917 u76 76) u112 112),Z1188,Z1188⟩,⟨Z2179,(R Z5659 u112 112),Z2179,Z2179⟩,⟨Z3073,(R Z6526 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z470,Z4132,(R Z7756 u116 116),Z470⟩,⟨Z1412,(R Z5050 u76 76),Z1412,Z1412⟩,⟨Z2401,(R (R Z5814 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6667,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,(R (R Z4478 u38 38) u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5191,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,Z6140,Z2665,Z2665⟩,⟨Z3446,(R Z7091 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R (R Z7291 u82 82) u116 116),(R u1 Z44 1)⟩,⟨Z974,Z4802,Z974,Z974⟩,⟨(R (R Z2080 u102 102) u112 112),Z5485,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2947 113),(R Z6366 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3958 u112 112),(R Z7539 u88 88),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),(R Z4958 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5704 u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3119 u116 116),(R Z6558 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,Z7829,(R u15 Z518 15)⟩,⟨Z1447,Z5089,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z5864 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6711,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1763 u102 102),Z5246,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,Z7138,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R Z7340 u116 116),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R (R Z4850 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,(R (R Z5589 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u90 Z2995 90),Z6414,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z356,Z4044,(R Z7566 u88 88),Z356⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z4995 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2329,Z5736,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6586,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4327,Z618,Z618⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6050,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6955 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4615 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R Z5279 u38 38) u102 102),(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨(R u86 Z2797 86),(R Z6219 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3551,(R (R Z7174 u82 82) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3813,(R Z7412 u94 94),(R u1 Z206 1)⟩,⟨Z1130,Z4881,Z1130,Z1130⟩,⟨Z2155,(R (R Z5623 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u63 Z3025 63),Z6470,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7688 u94 94),(R u1 Z414 1)⟩,⟨Z1376,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1376,Z1376⟩,⟨Z2358,(R (R Z5793 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3201,Z6626,Z3201,Z3201⟩⟩,⟨⟨Z676,Z4427,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5158 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6094,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7049 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4708,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,Z5311,Z1983,Z1983⟩,⟨Z2855,Z6255,Z2855,Z2855⟩,⟨Z3595,(R (R Z7211 u82 82) u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7228 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4718 u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2006,(R Z5439 u112 112),Z2006,Z2006⟩,⟨Z2875,Z6264,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7491 u88 88),(R u65 Z226 65)⟩,⟨Z1151,(R Z4900 u112 112),Z1151,Z1151⟩,⟨(R u108 Z2166 108),Z5637,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3037 63),(R Z6495 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4095 u76 76),(R (R Z7702 u94 94) u116 116),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5032 u76 76) u112 112),Z1390,Z1390⟩,⟨(R Z2369 u38 38),(R (R Z5800 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3214,(R Z6642 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z688,Z4444,Z688,Z688⟩,⟨Z1624,(R (R Z5163 u38 38) u102 102),Z1624,Z1624⟩,⟨(R u49 Z2610 49),Z6110,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z7058,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R (R Z7262 u82 82) u116 116),(R u65 Z28 65)⟩,⟨Z960,Z4756,Z960,Z960⟩,⟨Z2039,Z5462,Z2039,Z2039⟩,⟨Z2912,Z6326,Z2912,Z2912⟩⟩,⟨⟨Z275,Z3868,(R (R Z7520 u88 88) u94 94),Z275⟩,⟨Z1199,(R Z4924 u76 76),Z1199,Z1199⟩,⟨Z2204,(R (R Z5674 u38 38) u102 102),Z2204,Z2204⟩,⟨(R Z3094 u44 44),Z6538,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4146,(R Z7767 u116 116),(R Z484 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5055 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5828 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6692 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4500 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5213 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6156,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z7116,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7308 u88 88),(R u65 Z66 65)⟩,⟨Z983,Z4811,Z983,Z983⟩,⟨Z2104,Z5492,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z6379 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R Z7548 u88 88),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z4965 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z5719 u38 38) u102 102),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3128 63),Z6564,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4196,(R Z7841 u116 116),(R u79 Z555 79)⟩,⟨Z1468,Z5095,Z1468,Z1468⟩,⟨(R u113 Z2526 113),Z5891,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z6903 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),Z4551,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5257,Z1809,Z1809⟩,⟨(R Z2775 u22 22),(R Z6195 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3517,(R Z7155 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3760,(R Z7367 u116 116),(R u68 Z173 68)⟩,⟨(R u86 Z1059 86),Z4857,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2134,(R (R Z5599 u38 38) u102 102),Z2134,Z2134⟩,⟨Z3003,Z6436,Z3003,Z3003⟩⟩,⟨⟨Z377,(R Z4056 u76 76),Z7643,Z377⟩,⟨Z1341,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1341,Z1341⟩,⟨Z2342,Z5742,Z2342,Z2342⟩,⟨Z3184,(R Z6592 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5135,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6064,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),Z6978,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4632,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z5288 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6227 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3560,(R Z7181 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7235 u82 82) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4730,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2019,Z5443,Z2019,Z2019⟩,⟨Z2882,(R Z6282 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z7502 u88 88),(R u65 Z238 65)⟩,⟨Z1168,(R Z4906 u76 76),Z1168,Z1168⟩,⟨Z2172,(R Z5647 u112 112),Z2172,Z2172⟩,⟨(R u127 Z3051 127),(R Z6502 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4108 u76 76) u112 112),(R Z7717 u94 94),(R u65 Z447 65)⟩,⟨Z1399,(R Z5039 u76 76),Z1399,Z1399⟩,⟨Z2393,(R (R Z5804 u38 38) u102 102),Z2393,Z2393⟩,⟨Z3224,Z6658,Z3224,Z3224⟩⟩,⟨⟨Z692,(R Z4456 u112 112),Z692,Z692⟩,⟨Z1630,Z5175,Z1630,Z1630⟩,⟨(R u113 Z2635 113),(R Z6126 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7083 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R Z7272 u82 82),(R u65 Z32 65)⟩,⟨Z965,Z4765,Z965,Z965⟩,⟨(R u36 Z2049 36),(R (R Z5475 u38 38) u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),Z6346,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3876,(R Z7525 u88 88),(R u86 Z285 86)⟩,⟨(R Z1203 u22 22),(R Z4934 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u108 Z2218 108),(R (R Z5679 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z6544,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z503,Z4158,Z7799,Z503⟩,⟨Z1427,Z5061,Z1427,Z1427⟩,⟨(R Z2476 u44 44),(R Z5843 u112 112),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6702 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4517 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1727 36),Z5220,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2719 49),Z6162,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z7124 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7313 u88 88),(R u1 Z100 1)⟩,⟨(R u68 Z1004 68),(R Z4834 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2109,(R Z5503 u112 112),Z2109,Z2109⟩,⟨Z2977,(R (R Z6391 u88 88) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4015 u38 38) u102 102),(R Z7553 u88 88),(R u79 Z340 79)⟩,⟨Z1277,(R Z4984 u76 76),Z1277,Z1277⟩,⟨Z2312,(R (R Z5723 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z6570,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z568,(R (R Z4218 u38 38) u102 102),Z568,Z568⟩,⟨Z1490,Z5101,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z5943 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6915 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4604 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5262,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6200 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3525,Z7161,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3764,Z7375,(R (R u68 Z190 68) u100 100)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z4870 u38 38) u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2142,Z5605,Z2142,Z2142⟩,⟨Z3008,Z6448,Z3008,Z3008⟩⟩,⟨⟨(R u68 Z386 68),(R Z4072 u76 76),(R Z7657 u116 116),(R u68 Z386 68)⟩,⟨Z1362,(R (R Z5008 u76 76) u112 112),Z1362,Z1362⟩,⟨Z2347,(R Z5748 u112 112),Z2347,Z2347⟩,⟨Z3194,Z6598,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4362,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,Z5141,Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z6078,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7025,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R Z5299 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6238 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3578,(R (R Z7203 u82 82) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u65 Z20 65)⟩,⟨Z935,(R Z4739 u76 76),Z935,Z935⟩,⟨Z2027,Z5451,Z2027,Z2027⟩,⟨Z2888,(R Z6294 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z249,Z3849,(R Z7508 u88 88),Z249⟩,⟨(R Z1179 u88 88),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2176 108),(R (R Z5654 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),(R Z6520 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4116 u76 76),(R Z7751 u116 116),Z455⟩,⟨Z1403,(R (R Z5047 u76 76) u112 112),Z1403,Z1403⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3228 u94 94),(R Z6663 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z702,Z4466,Z702,Z702⟩,⟨(R Z1655 u94 94),(R Z5188 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u36 Z2657 36),Z6132,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3434,(R Z7087 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R (R Z7280 u82 82) u116 116),(R u1 Z41 1)⟩,⟨Z970,(R Z4780 u112 112),Z970,Z970⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5479 u38 38) u102 102),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6362 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3882,(R Z7532 u88 88),Z300⟩,⟨Z1235,(R Z4954 u76 76),Z1235,Z1235⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨Z3110,Z6554,Z3110,Z3110⟩⟩,⟨⟨Z512,Z4172,(R Z7820 u116 116),Z512⟩,⟨(R u90 Z1435 90),(R Z5069 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2509 49),(R Z5853 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6707 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4527,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5243 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2733 113),(R Z6170 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,Z7133,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3743,Z7324,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1044 u22 22),(R (R Z4840 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2115,Z5507,Z2115,Z2115⟩,⟨(R Z2990 u26 26),(R Z6406 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4034 u112 112),(R Z7562 u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1318 90),(R Z4990 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2326,Z5730,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6578,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4320,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1495 u94 94),Z5120,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6038,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6950 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4610 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1821 36),Z5267,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2790,(R Z6210 u82 82),Z2790,Z2790⟩,⟨Z3545,(R Z7170 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3794,Z7387,Z194⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4874 u38 38) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2146,(R (R Z5619 u38 38) u102 102),Z2146,Z2146⟩,⟨Z3012,Z6458,Z3012,Z3012⟩⟩,⟨⟨(R u68 Z397 68),(R Z4078 u76 76),(R Z7682 u116 116),(R u68 Z397 68)⟩,⟨Z1369,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1369,Z1369⟩,⟨Z2352,Z5752,Z2352,Z2352⟩,⟨Z3198,(R Z6619 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5146,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6090 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R Z7043 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4696 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,(R Z5308 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6248,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3591,(R (R Z7207 u82 82) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7253 u82 82),(R u65 Z24 65)⟩,⟨Z949,(R (R Z4747 u76 76) u112 112),Z949,Z949⟩,⟨(R u36 Z2035 36),Z5457,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2908 u88 88) u116 116),Z6314,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,(R (R Z7514 u88 88) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1189,(R Z4918 u76 76),Z1189,Z1189⟩,⟨Z2181,Z5660,Z2181,Z2181⟩,⟨Z3075,(R Z6530 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z472,Z4138,Z7758,Z472⟩,⟨Z1413,(R (R Z5051 u76 76) u112 112),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5815 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6670,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R (R Z4480 u38 38) u102 102),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5192,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2666 36),Z6142,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3452,(R (R Z7092 u88 88) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R Z7293 u88 88),(R u1 Z45 1)⟩,⟨Z975,(R (R Z4804 u38 38) u102 102),Z975,Z975⟩,⟨(R (R Z2081 u100 100) u112 112),Z5486,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6368 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3974 u76 76),(R Z7540 u88 88),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R Z4959 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z5706,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3124,(R Z6559 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4182,(R Z7831 u116 116),(R u15 Z519 15)⟩,⟨Z1452,Z5090,Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z5869 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R Z6887 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4544,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6182 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,Z7144,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,Z7355,(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z4851,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2125,Z5591,Z2125,Z2125⟩,⟨Z2997,Z6416,Z2997,Z2997⟩⟩,⟨⟨Z357,Z4046,(R Z7620 u116 116),Z357⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4997 u76 76),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2330,Z5737,Z2330,Z2330⟩,⟨Z3175,Z6587,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4328,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5129 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6054,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4616 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R (R Z5281 u38 38) u102 102) u112 112),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R Z2800 u102 102),(R Z6220 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,(R Z7176 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3814,(R Z7423 u94 94),(R u1 Z211 1)⟩,⟨Z1132,Z4882,Z1132,Z1132⟩,⟨Z2156,(R (R Z5624 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u63 Z3030 63),(R Z6482 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7690 u94 94),(R u1 Z415 1)⟩,⟨Z1381,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1381,Z1381⟩,⟨Z2360,(R (R Z5795 u38 38) u102 102),Z2360,Z2360⟩,⟨Z3203,Z6628,Z3203,Z3203⟩⟩,⟨⟨Z677,(R (R Z4434 u38 38) u102 102),Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5159 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6098,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3375,(R (R Z7050 u82 82) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4710 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z5431,Z1989,Z1989⟩,⟨Z2859,Z6256,Z2859,Z2859⟩,⟨Z3596,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7229 u82 82),(R u1 Z6 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4720 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2009,Z5440,Z2009,Z2009⟩,⟨Z2878,Z6270,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7494 u88 88),(R u65 Z227 65)⟩,⟨Z1154,Z4901,Z1154,Z1154⟩,⟨Z2167,(R Z5639 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3045 127),(R Z6496 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4098 u76 76),(R Z7708 u94 94),(R u65 Z440 65)⟩,⟨Z1392,(R Z5035 u76 76),Z1392,Z1392⟩,⟨Z2380,(R (R Z5801 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3215,(R Z6644 u116 116),Z3215,Z3215⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨Z1627,(R (R Z5164 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2632 113),(R Z6114 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7062,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7265 u82 82),(R u65 Z29 65)⟩,⟨Z961,Z4757,Z961,Z961⟩,⟨Z2040,Z5463,Z2040,Z2040⟩,⟨(R u49 Z2914 49),Z6334,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3873,(R (R Z7521 u88 88) u94 94),(R u86 Z276 86)⟩,⟨Z1200,(R Z4926 u76 76),Z1200,Z1200⟩,⟨(R Z2212 u44 44),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z6539,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4148,Z7778,(R u90 Z491 90)⟩,⟨(R u90 Z1422 90),(R Z5056 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5832 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6694,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4506,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5216,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6158 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,(R Z7119 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R (R Z7309 u88 88) u94 94),(R u65 Z68 65)⟩,⟨Z985,Z4812,Z985,Z985⟩,⟨Z2105,Z5493,Z2105,Z2105⟩,⟨Z2961,(R Z6386 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R (R Z7549 u88 88) u116 116),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R Z4979 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R (R Z5720 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6566,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4202,Z7851,(R u79 Z556 79)⟩,⟨Z1469,(R Z5098 u112 112),Z1469,Z1469⟩,⟨(R u113 Z2527 113),Z5915,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z6905 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4592 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1811,(R (R Z5259 u38 38) u102 102),Z1811,Z1811⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6196 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3521,Z7157,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3761,Z7371,(R u68 Z179 68)⟩,⟨Z1063,Z4858,Z1063,Z1063⟩,⟨Z2135,Z5601,Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R Z6438 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4061 u76 76),Z7645,(R Z378 u4 4)⟩,⟨Z1343,(R Z5004 u76 76),Z1343,Z1343⟩,⟨Z2343,(R Z5743 u112 112),Z2343,Z2343⟩,⟨Z3186,Z6594,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z646 79),Z4352,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5136,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6066,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u112 112),(R Z6979 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4636 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z5289,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6230 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3561,(R (R Z7185 u82 82) u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7236 u82 82),(R u1 Z12 1)⟩,⟨Z917,(R Z4733 u76 76),Z917,Z917⟩,⟨Z2022,(R (R Z5445 u38 38) u102 102),Z2022,Z2022⟩,⟨Z2883,Z6286,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R Z7503 u88 88),(R u65 Z239 65)⟩,⟨Z1171,(R Z4908 u76 76),Z1171,Z1171⟩,⟨(R u108 Z2173 108),(R Z5649 u112 112),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3056 127),(R Z6506 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4110 u76 76),(R Z7719 u94 94),(R u65 Z449 65)⟩,⟨Z1400,(R Z5041 u76 76),Z1400,Z1400⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z5807 u38 38) u102 102) u112 112),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3225 u94 94),Z6659,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4460,Z693,Z693⟩,⟨Z1631,Z5177,Z1631,Z1631⟩,⟨(R u113 Z2636 113),(R Z6128 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7084 u88 88) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z7274 u82 82),(R u65 Z34 65)⟩,⟨Z966,Z4769,Z966,Z966⟩,⟨Z2050,(R (R Z5476 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u49 Z2927 49),(R Z6350 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3879,(R Z7527 u88 88),(R u86 Z287 86)⟩,⟨(R Z1204 u22 22),(R Z4935 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u108 Z2219 108),(R Z5683 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,Z6546,Z3101,Z3101⟩⟩,⟨⟨(R u90 Z504 90),Z4160,(R Z7800 u116 116),(R u90 Z504 90)⟩,⟨Z1429,Z5062,Z1429,Z1429⟩,⟨(R Z2477 u44 44),Z5844,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6703 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4518 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),Z5221,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z6163,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R Z7127 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R (R Z7317 u88 88) u116 116),(R u1 Z102 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4835,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R Z5504 u112 112),Z2110,Z2110⟩,⟨Z2986,(R Z6394 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4016 u38 38) u102 102),(R (R Z7554 u88 88) u116 116),(R u79 Z341 79)⟩,⟨Z1280,(R (R Z4987 u76 76) u112 112),Z1280,Z1280⟩,⟨Z2317,(R (R Z5724 u38 38) u102 102),Z2317,Z2317⟩,⟨(R u127 Z3153 127),Z6572,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4220 u38 38) u102 102),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1491,Z5115,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z5947,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6929 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5264 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2781,(R Z6202 u82 82),Z2781,Z2781⟩,⟨Z3536,Z7162,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3765,Z7376,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z4871 u38 38) u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2143,Z5606,Z2143,Z2143⟩,⟨(R u90 Z3009 90),(R Z6451 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4074 u76 76),(R Z7670 u116 116),(R u68 Z390 68)⟩,⟨Z1363,(R Z5009 u76 76),Z1363,Z1363⟩,⟨Z2348,(R Z5749 u112 112),Z2348,Z2348⟩,⟨Z3195,Z6599,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5142,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6079,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z7035 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R Z4680 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1919 u102 102),Z5300,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3579,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7248 u82 82),(R u65 Z21 65)⟩,⟨Z940,(R Z4740 u76 76),Z940,Z940⟩,⟨Z2028,Z5452,Z2028,Z2028⟩,⟨Z2899,(R Z6306 u94 94),Z2899,Z2899⟩⟩,⟨⟨Z258,Z3854,(R (R Z7509 u88 88) u116 116),Z258⟩,⟨(R Z1180 u88 88),(R Z4914 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2177 108),Z5655,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4118 u76 76),Z7753,Z459⟩,⟨Z1404,(R Z5048 u76 76),Z1404,Z1404⟩,⟨(R Z2399 u102 102),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3229 u94 94),(R Z6664 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z704,Z4468,Z704,Z704⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5189 u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2658,Z6134,Z2658,Z2658⟩,⟨Z3436,(R Z7088 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R (R Z7287 u82 82) u116 116),(R u1 Z42 1)⟩,⟨Z971,Z4781,Z971,Z971⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5480 u38 38) u102 102),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6363 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R Z7535 u88 88),(R u15 Z308 15)⟩,⟨Z1248,(R Z4955 u76 76),Z1248,Z1248⟩,⟨Z2241,(R Z5702 u112 112),Z2241,Z2241⟩,⟨(R u108 Z3113 108),Z6555,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4174 u112 112),(R Z7827 u116 116),(R u15 Z513 15)⟩,⟨Z1438,Z5070,Z1438,Z1438⟩,⟨(R u49 Z2510 49),(R Z5859 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6708 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4538 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5244,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2738 113),(R Z6172 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R Z7134 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3745,(R Z7332 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1045 u22 22),(R Z4845 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2116,Z5508,Z2116,Z2116⟩,⟨(R Z2991 u26 26),Z6410,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z349,(R Z4036 u112 112),(R Z7563 u88 88),Z349⟩,⟨(R u90 Z1324 90),(R Z4991 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,Z5731,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6579,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4324,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1496 u94 94),Z5124,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z6040,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6952 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4611 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),(R (R Z5277 u38 38) u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u86 Z2792 86),(R Z6211 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3547,(R Z7171 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,(R (R Z7400 u88 88) u94 94),(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z4875 u38 38) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2153,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2153,Z2153⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨(R Z403 u88 88),(R Z4079 u76 76),Z7683,(R Z403 u88 88)⟩,⟨Z1370,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1370,Z1370⟩,⟨Z2354,(R (R Z5791 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3199,(R Z6620 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z669,Z4425,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5147,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6091 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7046 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4704,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5309 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6250 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3593,(R (R Z7208 u82 82) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R (R Z7254 u82 82) u116 116),(R u65 Z25 65)⟩,⟨Z950,(R Z4748 u76 76),Z950,Z950⟩,⟨(R u36 Z2036 36),Z5458,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2909 u88 88),Z6316,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3863,(R (R Z7515 u88 88) u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1190,(R Z4919 u76 76),Z1190,Z1190⟩,⟨Z2187,Z5661,Z2187,Z2187⟩,⟨Z3082,Z6534,Z3082,Z3082⟩⟩,⟨⟨(R Z480 u26 26),Z4140,(R Z7763 u116 116),(R Z480 u26 26)⟩,⟨Z1414,(R (R Z5052 u76 76) u112 112),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5816 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z6671,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4484,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5209,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),Z6144,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3454,(R Z7093 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3703,(R Z7296 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,Z4807,Z977,Z977⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5487,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2953 113),(R Z6370 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3976 u76 76),(R Z7542 u88 88),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),(R (R Z4962 u76 76) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z5707,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u63 Z3125 63),(R Z6560 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,(R Z7837 u116 116),(R u15 Z531 15)⟩,⟨Z1454,Z5091,Z1454,Z1454⟩,⟨(R u49 Z2518 49),(R Z5870 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6899,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4546,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R (R Z5249 u38 38) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z6186 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,Z7356,(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z4853,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,(R Z5594 u112 112),Z2130,Z2130⟩,⟨(R u90 Z2998 90),Z6422,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z368,Z4048,(R Z7634 u94 94),Z368⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4999 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2338,(R Z5739 u112 112),Z2338,Z2338⟩,⟨Z3177,Z6588,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4334 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5131,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6058 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z6972,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4618 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R Z5282 u38 38) u102 102),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨Z2806,(R (R Z6222 u82 82) u116 116),Z2806,Z2806⟩,⟨Z3555,(R (R Z7177 u82 82) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3817,(R Z7431 u116 116),(R u1 Z213 1)⟩,⟨Z1135,Z4891,Z1135,Z1135⟩,⟨(R u108 Z2163 108),(R Z5634 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3031 63),(R Z6484 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7693 u94 94),(R u1 Z423 1)⟩,⟨Z1382,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1382,Z1382⟩,⟨Z2361,(R (R Z5797 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3208,Z6630,Z3208,Z3208⟩⟩,⟨⟨Z678,(R (R Z4436 u38 38) u102 102),Z678,Z678⟩,⟨Z1606,(R (R Z5160 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2594,(R Z6102 u82 82),Z2594,Z2594⟩,⟨Z3376,(R Z7051 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4712 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1990,Z5432,Z1990,Z1990⟩,⟨Z2863,Z6258,Z2863,Z2863⟩,⟨Z3602,(R (R Z7214 u82 82) u88 88),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7231 u82 82),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),Z4722,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2015,Z5441,Z2015,Z2015⟩,⟨Z2880,Z6272,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R (R Z7498 u88 88) u116 116),(R u65 Z232 65)⟩,⟨Z1155,Z4902,Z1155,Z1155⟩,⟨Z2168,Z5640,Z2168,Z2168⟩,⟨(R u127 Z3049 127),(R Z6498 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4100 u76 76),(R Z7714 u94 94),(R u65 Z441 65)⟩,⟨Z1393,(R Z5037 u76 76),Z1393,Z1393⟩,⟨Z2381,(R (R Z5802 u38 38) u102 102),Z2381,Z2381⟩,⟨Z3217,Z6646,Z3217,Z3217⟩⟩,⟨⟨Z690,Z4450,Z690,Z690⟩,⟨Z1628,Z5167,Z1628,Z1628⟩,⟨(R u113 Z2633 113),Z6118,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7067,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R (R Z7269 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z963,(R (R Z4759 u38 38) u102 102),Z963,Z963⟩,⟨(R u36 Z2047 36),(R (R Z5473 u38 38) u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2917 49),(R Z6338 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3874,(R Z7522 u88 88),(R u86 Z281 86)⟩,⟨Z1201,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1201,Z1201⟩,⟨(R Z2214 u44 44),(R (R Z5677 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6540,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4154 u38 38) u102 102),Z7781,(R u90 Z495 90)⟩,⟨(R u90 Z1424 90),Z5058,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6698,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4508,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5218 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6159 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R Z7120 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R Z7310 u88 88),(R u65 Z70 65)⟩,⟨Z988,Z4827,Z988,Z988⟩,⟨Z2107,Z5496,Z2107,Z2107⟩,⟨Z2965,(R Z6388 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4008,(R Z7550 u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1271 90),(R Z4980 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,(R (R (R Z5721 u38 38) u102 102) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6567,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4210,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5099,Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z5939,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z6910 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4594 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),Z5260,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6198 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3522,Z7159,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3762,Z7373,(R (R u68 Z188 68) u76 76)⟩,⟨Z1075,(R (R Z4868 u38 38) u102 102),Z1075,Z1075⟩,⟨Z2136,Z5602,Z2136,Z2136⟩,⟨(R u90 Z3006 90),(R Z6440 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4063 u76 76),(R Z7649 u116 116),(R u68 Z380 68)⟩,⟨Z1355,(R Z5006 u76 76),Z1355,Z1355⟩,⟨Z2344,Z5744,Z2344,Z2344⟩,⟨Z3191,Z6595,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z647 79),(R Z4356 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5139 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2545 49),Z6068,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z6994,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z5294 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6231 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3572,(R Z7195 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7241 u82 82) u94 94),(R u1 Z18 1)⟩,⟨Z922,(R Z4736 u76 76),Z922,Z922⟩,⟨Z2024,Z5447,Z2024,Z2024⟩,⟨Z2884,Z6290,Z2884,Z2884⟩⟩,⟨⟨Z244,Z3847,(R Z7505 u88 88),Z244⟩,⟨(R Z1176 u88 88),(R Z4909 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2174 108),Z5650,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3057 127),(R Z6510 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u76 76),Z7740,(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5043 u76 76) u112 112),Z1401,Z1401⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5808 u38 38) u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R Z3226 u94 94),Z6660,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4462,Z694,Z694⟩,⟨(R (R Z1653 u88 88) u94 94),Z5178,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2645 u116 116),Z6130,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3689,(R (R Z7275 u82 82) u116 116),Z35⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨(R Z2054 u38 38),(R (R (R Z5477 u38 38) u102 102) u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6354 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R (R Z7528 u88 88) u116 116),(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),(R Z4936 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 Z2223 108),Z5692,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3107 108),Z6547,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4168,(R Z7816 u116 116),(R u90 Z505 90)⟩,⟨(R u90 Z1431 90),(R (R Z5064 u38 38) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2478,(R Z5847 u112 112),Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z6704 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4519 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1758,Z5236,Z1758,Z1758⟩,⟨(R u113 Z2731 113),Z6166,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z7130,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R Z7319 u88 88),(R u1 Z104 1)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z2112,(R Z5505 u112 112),Z2112,Z2112⟩,⟨(R Z2987 u26 26),(R Z6398 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4020,(R Z7556 u88 88),(R u79 Z343 79)⟩,⟨Z1287,(R Z4988 u76 76),Z1287,Z1287⟩,⟨Z2318,(R Z5728 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6574,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4234,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1493,Z5116,Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z6030,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,Z5265,Z1817,Z1817⟩,⟨(R u86 Z2783 86),(R Z6204 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3540,Z7168,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3771,Z7379,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z4872 u38 38) u102 102) u112 112),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2144,Z5607,Z2144,Z2144⟩,⟨(R u90 Z3010 90),Z6454,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u68 Z392 68),(R Z4076 u76 76),Z7671,(R u68 Z392 68)⟩,⟨Z1364,(R Z5010 u76 76),Z1364,Z1364⟩,⟨Z2349,Z5750,Z2349,Z2349⟩,⟨Z3196,Z6600,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6086,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,Z7036,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z787 79),Z4684,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1920 u102 102),(R Z5303 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6244,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3582,(R (R Z7205 u82 82) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7250 u82 82),(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z4742 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨Z2029,Z5453,Z2029,Z2029⟩,⟨(R Z2906 u116 116),Z6310,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3858,(R Z7511 u88 88),(R Z268 u22 22)⟩,⟨Z1187,(R Z4916 u76 76),Z1187,Z1187⟩,⟨(R u108 Z2178 108),Z5656,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3071,(R (R Z6524 u94 94) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4122,Z7755,Z460⟩,⟨Z1411,(R Z5049 u76 76),Z1411,Z1411⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z5813 u38 38) u102 102) u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3233 63),Z6666,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,Z4470,Z706,Z706⟩,⟨(R Z1657 u88 88),Z5190,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2664 36),Z6136,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3437,(R Z7089 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7288 u82 82),(R u1 Z43 1)⟩,⟨Z972,Z4800,Z972,Z972⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5484 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R Z6364 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R (R Z7536 u88 88) u116 116),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2271 108),(R Z5703 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3116 108),Z6556,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4176 u112 112),Z7828,(R u15 Z517 15)⟩,⟨(R Z1445 u76 76),Z5072,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2511 49),(R Z5863 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6710,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4540 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1762 u100 100),Z5245,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6174 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,Z7136,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3746,Z7336,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1046 u22 22),Z4846,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z5587,Z2121,Z2121⟩,⟨Z2992,Z6412,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4040,(R (R Z7565 u88 88) u116 116),Z353⟩,⟨(R u90 Z1330 90),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2328,Z5735,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4325,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1497 u94 94),Z5125,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z6042,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R Z6953 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z758,(R (R Z4613 u38 38) u102 102),Z758,Z758⟩,⟨(R u36 Z1830 36),(R (R Z5278 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u86 Z2794 86),(R Z6218 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3550,Z7172,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,(R Z7404 u88 88),(R u1 Z201 1)⟩,⟨Z1129,(R Z4879 u112 112),Z1129,Z1129⟩,⟨Z2154,(R (R Z5622 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z6466,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,(R Z4080 u76 76),(R Z7685 u116 116),Z406⟩,⟨Z1375,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1375,Z1375⟩,⟨Z2355,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2355,Z2355⟩,⟨Z3200,Z6622,Z3200,Z3200⟩⟩,⟨⟨Z671,Z4426,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5157 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6092 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z7047 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4706,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,Z5310,Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6254,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3594,(R (R Z7209 u82 82) u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7256 u82 82),(R u65 Z26 65)⟩,⟨Z951,(R Z4749 u76 76),Z951,Z951⟩,⟨(R u36 Z2037 36),(R Z5460 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6318,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,(R (R Z7518 u88 88) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1191,(R Z4920 u76 76),Z1191,Z1191⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨Z3086,Z6535,Z3086,Z3086⟩⟩,⟨⟨Z481,Z4142,Z7764,Z481⟩,⟨(R Z1415 u26 26),(R (R Z5053 u76 76) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5819 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6690 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4492,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5210,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,Z6148,Z2669,Z2669⟩,⟨Z3456,(R Z7094 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3704,Z7299,(R u68 (R u65 Z63 65) 68)⟩,⟨Z979,(R Z4809 u112 112),Z979,Z979⟩,⟨Z2083,(R Z5490 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6374 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3978,(R Z7545 u88 88),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z4963 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3126 63),Z6562,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4186,Z7838,(R u79 Z550 79)⟩,⟨Z1464,(R (R Z5093 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z5871 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),Z6900,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z5251,Z1791,Z1791⟩,⟨Z2753,(R (R Z6190 u82 82) u94 94),Z2753,Z2753⟩,⟨Z3501,Z7151,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7359 u116 116),(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),(R Z4855 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,Z5596,Z2131,Z2131⟩,⟨(R u90 Z3001 90),Z6426,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z369,(R Z4050 u76 76),(R (R Z7640 u94 94) u116 116),Z369⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5000 u76 76),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2339,Z5740,Z2339,Z2339⟩,⟨Z3182,(R Z6590 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4336 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z5133,Z1510,Z1510⟩,⟨Z2541,Z6062,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z6973,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4620 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5283 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z6224 u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3557,(R Z7178 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,Z7470,(R u65 Z221 65)⟩,⟨Z1141,(R Z4894 u112 112),Z1141,Z1141⟩,⟨(R u108 Z2164 108),Z5635,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3035 63),Z6490,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z7694 u94 94) u116 116),(R u1 Z426 1)⟩,⟨Z1388,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1388,Z1388⟩,⟨Z2364,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2364,Z2364⟩,⟨Z3209,Z6638,Z3209,Z3209⟩⟩,⟨⟨Z681,Z4438,Z681,Z681⟩,⟨Z1617,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2597 49),(R Z6104 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7052 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4714 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z5434 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2871,Z6260,Z2871,Z2871⟩,⟨Z3603,(R Z7220 u82 82),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31914 ok31914)
