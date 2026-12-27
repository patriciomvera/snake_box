import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s30335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 3154436103) (lf 783705508053106704) (lf 3154436103) (lf 3154436103)) (node (lf 120410416455883) (lf 860285394758287372) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517101) (lf 801731996492808228) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 112160655638556) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 14966882372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936103172250681396) (lf 8117333095634495160358) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 9298023803242437673012) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 93467615510536) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 101167015591986) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 13087801408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 8560172032700990390284) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1062977062656868412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 7527136352371890192400) (lf 2617548809) (lf 2617548809)) (node (lf 59929625469003) (lf 107764957872148) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 11945787428) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474035109892) (lf 3342709) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 8265105201110486532124) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 14496292952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 9002839861568947552294) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237139) (lf 89620667629596) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 111059801817096) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 134152364916786) (lf 1056887) (lf 1056887))) (node (node (lf 778273) (lf 1135019267223158860) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 13691191372) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 4026826772) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 8707908145663846449220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 1008885489422041104) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1062970472097464516) (lf 127556167467044) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723048) (lf 120952453562404) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3539325) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 105564793733166) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 630578717038575624) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 108862791794726) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101165808402568) (lf 1080962877555081268) (lf 101165808402568) (lf 101165808402568)) (node (lf 94905178124558541550665770) (lf 119858981978166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 76969840640012) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 118759604551736) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 16107044899) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 119861129461846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 97860561813524) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 127557845188696) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 7084387479601361141788) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 122607895019576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 16375513124) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784716) (lf 837759150552727568) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93091568025198314593337380) (lf 7084369478396991160372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398229021) (lf 882780298319003656) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 101166478721066) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 918836589504331834) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 12483231802) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 7231871351402665394188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 909835981346619452) (lf 17249050817) (lf 17249050817))) (node (node (lf 1843361) (lf 1135026963804553306) (lf 1843361) (lf 1843361)) (node (lf 15638143173) (lf 9298167939321234718810) (lf 15638143173) (lf 15638143173)) (node (lf 110016824881924623630630988) (lf 1098986069003108372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309875)))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 98965710602256) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410282221707) (lf 909832137485139980) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906676941) (lf 11140382756) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 9298077833243826683932) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 1062957277017636932) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576181) (lf 6789203551122010554406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931262867980292) (lf 918823944650850332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 9298077846437966217268) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 828737102253850632) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 990889780730888242) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736230924) (lf 1008911876090257472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 8855446067257749012544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 8707773006888699510796) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 8117477227315245695044) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 9298023783451228373008) (lf 7046750217) (lf 7046750217)) (node (lf 51132458639373) (lf 1826836) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 101159096746020) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 102816619585683) (lf 9298167905236374257692) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 15570108479) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 11140562982) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 11678277678) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450662432) (lf 127552476479496) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138689183988937637950) (lf 882806686598266936) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 963883583041880142) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 8265123241897275113548) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 120952453365780) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 134153707094086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 6862999529118679597084) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 882810541734133802) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194345) (lf 13153894436) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 9298023799943902789678) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 8117197971152999383048) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955257345633878072) (lf 120957419880486) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 972878685320429704) (lf 864791194952532022) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 138001260109995) (lf 138550679928886) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 747674506507878412) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 134152767569976) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 1335416) (lf 2214830097) (lf 2214830097)) (node (lf 13893165191) (lf 138552827412566) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 1098976173398310932) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 129757136912476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1140924423) (lf 3440993) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594819598) (lf 8855274910680699322396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 1004418177973239864) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1044956066809085988) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 13087408144) (lf 9731940489) (lf 9731940489)) (node (lf 12349513906) (lf 9297978767246163886132) (lf 12349513906) (lf 12349513906)) (node (lf 68725987057693) (lf 1044909887320260616) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 1062942977796046890) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 963872585778118714) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 7600977398250670227520) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 9002758782482003574796) (lf 7047258181) (lf 7047258181)) (node (lf 1157563658807279808) (lf 990902974870536252) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 127557845958852) (lf 122604673597448) (lf 127557845958852) (lf 127557845958852)) (node (lf 13429788191944845590604) (lf 14496235540) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 990896930777956364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1098969576328445988) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 8265069172313467502620) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 14966898758) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908754100) (lf 97867675353126) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10182836931262867980292) (lf 963859940924637212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 119858847760436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 9002839845076273135624) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 8707746006181656166450) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 1135012670153392192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 113263388508236) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 120959433146436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 7046897673) (lf 918813496874467344) (lf 7046897673) (lf 7046897673)) (node (lf 130305886871749) (lf 105015708942372) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855513644349823500462) (lf 990893079265738788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13758505101) (lf 3187075) (lf 13758505101) (lf 13758505101)) (node (lf 8929043885775664726162) (lf 7527082325669036064814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272279) (lf 15839256684) (lf 15101272279) (lf 15101272279)) (node (lf 1112522164304265398) (lf 1044926379994873894) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897460) (lf 864791192066850870) (lf 105565532897460) (lf 105565532897460)) (node (lf 9445746397716005191840) (lf 8117540244724680163336) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2105567) (lf 1044936275599523896) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 1080977171206242382) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 9298167931624653324364) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032805) (lf 91263491948564) (lf 8121032805) (lf 8121032805)) (node (lf 3473695) (lf 129755928952906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79187223900077411688054791) (lf 3359067) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15771984011) (lf 98966515908636) (lf 15771984011) (lf 15771984011)) (node (lf 12322848423038629232654) (lf 1044940128319766570) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1153054011731837160) (lf 1098986069003108388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 105564055560256) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 8265069182209072152622) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675162) (lf 74770817384456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8117540261217354580006) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 963870386754863158) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078634) (lf 8265006138411358617658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 945832893064970252) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 9003074058645175894072) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044231) (lf 131956428636256) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 491540) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122439) (lf 3539297) (lf 1122439) (lf 1122439)) (node (lf 11745419407) (lf 7600923335263932383260) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 778300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 1099008059235991588) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 1008895936393117712) (lf 1543675923) (lf 1543675923)) (node (lf 16376070325) (lf 8264979113515059462196) (lf 16376070325) (lf 16376070325)) (node (lf 123709890977997) (lf 747672308961034248) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727732084845) (lf 8707746001783609655338) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696718364) (lf 8855355995265201438784) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 14764703804) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 6641530507245635469328) (lf 1368227) (lf 1368227)) (node (lf 127557845958792) (lf 882810539452432392) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175177963) (lf 16375513108) (lf 16175177963) (lf 16175177963)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 819734305072136208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 12818087956) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1044928579017981988) (lf 7449927759) (lf 7449927759))) (node (node (lf 15944059559941) (lf 3539315) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 131951865233436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415303) (lf 1044946177043005514) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 9002812839971183280166) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 1008892084880957468) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136309) (lf 138550545711156) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843423) (lf 990866690986704904) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 118759201898546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120957017759884) (lf 1008918477656555596) (lf 120957017759884) (lf 120957017759884)) (node (lf 565315) (lf 117661435084876) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9003056020057410568204) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 8707809066472044118084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1564708) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323242088) (lf 108856349261860) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 9297969756748374245422) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 16376389748) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 8117450189224807006246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458889) (lf 918833290969448500) (lf 12416458889) (lf 12416458889)) (node (lf 33539064422427) (lf 8265060179407863906358) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 8560172056890246201400) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 14631067738) (lf 1269903) (lf 1269903)) (node (lf 1026932878448541828) (lf 123159127523406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145189) (lf 1044926379994693652) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 118761349382226) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 9297969746852769595420) (lf 1941645) (lf 1941645)) (node (lf 131405532717255) (lf 11946156082) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 14496235556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 734172510832263184) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817037) (lf 747672307484622856) (lf 53332555817037) (lf 53332555817037)) (node (lf 114248065300118170422165562) (lf 9003001991155533185062) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3959644171) (lf 1080963977066709046) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026805) (lf 8265060181606887161914) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 1098955282677268492) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 990899676335603772) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 1008926174237950042) (lf 12953329821) (lf 12953329821)) (node (lf 13356277897) (lf 138554572243056) (lf 13356277897) (lf 13356277897)) (node (lf 9224444023324234301610) (lf 134148203708436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522863))) (node (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 8265006121918684200988) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 909834889686761540) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 7231889380094826070054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 7600923348458071916596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733389981) (lf 8560036922513145774088) (lf 121510733389981) (lf 121510733389981)) (node (lf 68726792364093) (lf 129753781469226) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 927847087293972544) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 927847084408291392) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1044912086343712780) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1044953867785797692) (lf 3326211) (lf 3326211))) (node (node (lf 6778429477) (lf 8264843985735028801552) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233317385855918146) (lf 1004418174752014344) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091621) (lf 1098997064119549972) (lf 139104396091621) (lf 139104396091621)) (lf 3440955))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 6862999522521609830416) (lf 6912598055) (lf 6912598055)) (node (lf 129206509478091) (lf 860288693293219852) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177933) (lf 91263491948580) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 1581201) (lf 7896125283639350624284) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 945863686705791044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724918087124272316468) (lf 8560054953404329705510) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 112162266251316) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053652125) (lf 97865662087176) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792886373586534460) (lf 9002839868166017318962) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 963875884313002048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8707745985290935238668) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1099005860212703292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 105562780467216) (lf 7046750245) (lf 7046750245)) (node (lf 51132458688525) (lf 111063492804628) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 990889780730806308) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 133602945179827) (lf 8265123215508996046876) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 14967046232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 882796790993616934) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237127) (lf 1134996726765027356) (lf 1237127) (lf 1237127)) (node (lf 66524816023605) (lf 9298239976024551850036) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695256) (lf 115457848393736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1056879) (lf 9002983983354093436978) (lf 1056879) (lf 1056879))) (node (node (lf 221207) (lf 1135019269370642508) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 138552156323916) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 107756703219732) (lf 16577781927) (lf 16577781927)) (node (lf 3326231) (lf 9003056050843736145988) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 7600842270470639566876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990904631520952460) (lf 801731999512805414) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200706664) (lf 127550328635428) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239495) (lf 3359103) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 8043645202929371578414) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 6124949611188743929864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 111061815083046) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118757994446984) (lf 1080962874132160564) (lf 118757994446984) (lf 118757994446984)) (node (lf 94905178124558541550665754) (lf 123157516910646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 882782497342128140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 120958627840056) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 16107462768) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 11945787412) (lf 8255266891) (lf 8255266891)) (node (lf 3457321) (lf 129756868477016) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 102265050841116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 882810542673657912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 990910671452045348) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 864780748316999696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93091568025198314593337364) (lf 7527091336166825705524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 9127100424) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 882798990016872490) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 927843788759089210) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 1044943972181000252) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 14564237449) (lf 1080987063925211232) (lf 14564237449) (lf 14564237449)) (node (lf 13429788193594314408036) (lf 1044943972181000212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 7896017190651223769104) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 9396019212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484301) (lf 972868784883023908) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1062972120760156228) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 801731997163995174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243008891726479364) (lf 927831143905607708) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 113261777895476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9298167940976811278492) (lf 101164197019656) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719085) (lf 1044932977064640562) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 1080969474624847936) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241696) (lf 1008911877701107776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 118756651761676) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 8707773037675025088580) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 3825508361) (lf 112159850332176) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 129755190755348) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 882806686598234148) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 3473785) (lf 9731940485) (lf 9731940485)) (node (lf 133603213631667) (lf 1134992876326813724) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297302) (lf 15570821224) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781975) (lf 945847186716327974) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 11677491246) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 123709890961569) (lf 129751499767816) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105595) (lf 12348522552) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 981897979403911246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259950268482) (lf 9298140910026889052236) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7584161895) (lf 127550328438804) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 118760812511306) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 1004410480452206634) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177961) (lf 990899676335603748) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 112161863598126) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 8559919828922833928200) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 127554489745446) (lf 2056315) (lf 2056315))) (node (node (lf 118759605141640) (lf 918834390481076278) (lf 118759605141640) (lf 118759605141640)) (node (lf 138001260109979) (lf 1135007169977974838) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 76969840771084) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 8560280143281303289912) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 1597560) (lf 4362346525) (lf 4362346525)) (node (lf 15503909063) (lf 123159932829786) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 12348489748) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 134155183489116) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 1140924421) (lf 1140924421)) (node (lf 11745452199) (lf 837755300651417628) (lf 11745452199) (lf 11745452199)) (node (lf 50033618214931) (lf 1044940129259290680) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1098999263142838308) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 963877532305375248) (lf 10805715085) (lf 10805715085)) (node (lf 134152768102578) (lf 7084387492795500675124) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718491165) (lf 1062924286098178056) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 7453367404769078444074) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 112163071557696) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 765688906493804556) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 1062960569982206012) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 131954482544752) (lf 319523) (lf 319523)) (node (lf 118760544960648) (lf 860285394489851912) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429788193594314358860) (lf 14764703764) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 7527091316375616405520) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634004080183119200394) (lf 1062954524816015372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 828755793682972708) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 117658213859356) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038389123694614) (lf 1044943978019749958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134706416615604) (lf 8117369124431514189862) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1243022086335799300) (lf 963877533110681628) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 882780298319200264) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 108863597101106) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120957017759898) (lf 13691543628) (lf 120957017759898) (lf 120957017759898)) (node (lf 17248559289) (lf 7896134317226884448332) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118569510) (lf 134149814779916) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490065) (lf 127556503011396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064718884) (lf 113259361976336) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 112713566560397) (lf 12818284580) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1044936275599491108) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 3219847) (lf 10537246853) (lf 10537246853)) (node (lf 8929061900174174208146) (lf 98967723868206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272279) (lf 15838576735) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393817) (lf 1062940778772791334) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12416376969) (lf 819754099167117364) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 9298023804341949300790) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 8560262102494514708488) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 1062950674377441336) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 113260637388878) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 1080976068808933452) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121098345) (lf 882796790993436692) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 134153975529546) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 7896017197248293535772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 860288695843356722) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 13288128548) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 112161125400643) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 882780298318872584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 8560262118987189125158) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 8855301948771138011194) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 972854491231846412) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 909834881834975292) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 1008923975214694486) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 15033368672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 118753161871380) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 9003056064037875679324) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907717) (lf 3162467) (lf 9731907717) (lf 9731907717)) (node (lf 16040452263) (lf 105563585773596) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 1826876) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 6567806593440074252326) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8855274923874838855732) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 91268592222216) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 9002920928561263624234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944730714125) (lf 102265521111098) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 918839885153534016) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 882782497342455820) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 15570108476) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 6862891436130552741904) (lf 1400995) (lf 1400995)) (node (lf 127557845942408) (lf 12818907144) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104127639757) (lf 1044950569250865172) (lf 139104127639757) (lf 139104127639757)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 7084387473004291375120) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 105014769303572) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 828760191729549348) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 3178869) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 10469965852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 1062960575552520266) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 828753594928267302) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691175943) (lf 1008913529384468508) (lf 3691175943) (lf 3691175943)) (node (lf 4362543159) (lf 8855401024664405458996) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 1044909887320457224) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 120958225186866) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270363) (lf 1008918479804039244) (lf 270363) (lf 270363)) (node (lf 581699) (lf 119860458373196) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 91262015537172) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 8117540277710028996676) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488267) (lf 131951059927056) (lf 32438747488267) (lf 32438747488267)) (node (lf 130306960629957) (lf 778276) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577380161132323242088) (lf 111055640952868) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 100067235512366) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 1062964973599031378) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 8560172046994641551398) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14563942537) (lf 13087703092) (lf 14563942537) (lf 14563942537)) (node (lf 67624059232299) (lf 8855355989767643299894) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 9003056017858387312648) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 8707746009480191049784) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 14631329882) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1062940778772611092) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260709) (lf 120960372670546) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 15839084684) (lf 7084369465202851627036) (lf 15839084684) (lf 15839084684)) (node (lf 113813078204559) (lf 14966734898) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 14764703780) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 810737552788455440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 11677925422) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057755) (lf 801715503818375176) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 8707908129171172032550) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 100066497855542) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 117660227125306) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 6272640659568023879692) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 1044942872669356092) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813469) (lf 1008926176385433690) (lf 15100813469) (lf 15100813469)) (node (lf 15638143175) (lf 16912449656) (lf 15638143175) (lf 15638143175)) (node (lf 1941613) (lf 13153894420) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 1004413780731969604) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306044981) (lf 7453250308979743342630) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 105565196386356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 8707610875103090622472) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419804) (lf 134151828045866) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 12885426211) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 9298086860234290741312) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 7453367388276404027404) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 1098997064119550012) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 9297861653864642740240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 1044940126038065160) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057823949) (lf 1062977062656868372) (lf 132507057823949) (lf 132507057823949)) (lf 3522875))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 3691307015) (lf 7084360451406527102992) (lf 3691307015) (lf 3691307015)) (node (lf 113813212455051) (lf 882810539720867852) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127590605) (lf 882796790993436708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 1974465) (lf 8043699236229295472668) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 990899682979577924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936101522781798452) (lf 8707628905994274553894) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 945853788618670227) (lf 864780749122306076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802102669479) (lf 8265060178308352278580) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520908) (lf 7748434226463977652232) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067245805) (lf 909824986230259762) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 981890282822516800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567457) (lf 12885884992) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611204) (lf 111060070252556) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 108864805060676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 3825524745) (lf 8265006115321614434320) (lf 3825524745) (lf 3825524745)) (node (lf 59928551710733) (lf 1564692) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 1044932977064558628) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 3375481) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816485367955) (lf 9298140883638609985564) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 14764728412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 891803990382575654) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499287) (lf 878301994572759086) (lf 1499287) (lf 1499287)) (node (lf 8120639541) (lf 7084387493895012302902) (lf 8120639541) (lf 8120639541)) (node (lf 106390194929471084095537184) (lf 118756383326216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 9003001997752602951730) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 13825761358) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 294932) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 9003074065242245660740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 107761535877253) (lf 3424599) (lf 107761535877253) (lf 107761535877253)) (node (lf 10994736881380117200906) (lf 95667980976156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062962225558880396) (lf 12819152934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107241) (lf 129749620326436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 8265006131814288850990) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 630578718649188360) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 8707773021182350671910) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 118759605141654) (lf 1135006073083625524) (lf 118759605141654) (lf 118759605141654)) (node (lf 94905178124558541550600218) (lf 131953610063926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 9395404812) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 127555697705016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 16107044931) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 131955757547606) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 972875381952888852) (lf 7181262891) (lf 7181262891)) (node (lf 3506473) (lf 134154915053656) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 7896044218846057807900) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 1004410481391730744) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1044953867785797668) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 918823943845543952) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93091568025198314593222676) (lf 100067638165556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725987057741) (lf 972852292208590856) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315707) (lf 909820588183748650) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 12483584058) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 9298167921729048674362) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 8117315066942334484492) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 13556596796) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 1080987068958376032) (lf 15101075617) (lf 15101075617)) (node (lf 15637979273) (lf 1135039055815180400) (lf 15637979273) (lf 15637979273)) (node (lf 13429734148749317144652) (lf 13556596756) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375413)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 8264952072126085890064) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416439435) (lf 14966423564) (lf 120410416439435) (lf 120410416439435)) (node (lf 9298240007368016167116) (lf 990883183660941348) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 1098986074036666436) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908754148) (lf 7231925408891845099558) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1243022086335799314) (lf 10940022812) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9076653869361651925158) (lf 9298086853637220974644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 8117396129536604045320) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304224719069) (lf 1098976173398392882) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1080969471201927232) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 9298167925027583557696) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 120955675049996) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 115461874925636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (node (lf 7046897701) (lf 7896125277042280857616) (lf 7046897701) (lf 7046897701)) (node (lf 59929625468941) (lf 134153237331988) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 12348489764) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3506553) (lf 10537279629) (lf 10537279629)) (node (lf 6863008549520194945170) (lf 6862999539014284247086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 189122443157590) (lf 15570108511) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577781943) (lf 972868784883204134) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 13087653934) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564942040) (lf 134149546344456) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105591) (lf 972878680487854136) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1008919577168183374) (lf 1319067) (lf 1319067)) (node (lf 1459208065340948484) (lf 8855446073854818779212) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8121032807) (lf 134148203511828) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 120959835799626) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 12550758539) (lf 7527082315773431414812) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 12819185706) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 1044942872669356068) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 8265060175009817395246) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675210) (lf 74769206771720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 129753513033766) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 12215148598) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 7600923351756606799930) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 882782497342259212) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 8707854095871248138296) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 16912769148) (lf 6509830173) (lf 6509830173)) (node (lf 14430036103) (lf 131956025983066) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 107756703416340) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 129757942218856) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452175) (lf 9297996768450533867548) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 107764957872188) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 1062977062656868388) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 981874338628845584) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134152768102578) (lf 7527109350565335220276) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861196) (lf 1098953083654012936) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9298289549712696230074) (lf 107763548586026) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 11658630518499585720348) (lf 7896125303430559924288) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852630117) (lf 801717703512834060) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1098989367538040892) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 127556637982856) (lf 105012487749640) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 15570108436) (lf 139104396091627) (lf 139104396091627)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 100065222246416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 1062972117002059788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 93462515236900) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 63225878437907) (lf 119857237147676) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415315) (lf 13556768842) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 8560090982201348735014) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 981874339434151964) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 131953475846196) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 9127297032) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 111062620389426) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084556) (lf 13691805772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 8265069198701746569292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 8117540246923703418892) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 129755526299716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 1333122668064718856) (lf 117657408552976) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629963) (lf 107764957872164) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856946281) (lf 1098979471933243428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472325) (lf 3309947) (lf 13758472325) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 7896017207143898185774) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777879) (lf 15839518828) (lf 1777879) (lf 1777879)) (node (lf 70926621122649) (lf 1098969576328626214) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14563860617) (lf 837768497676632116) (lf 14563860617) (lf 14563860617)) (node (lf 33539064487979) (lf 7600977392753112088630) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564909216) (lf 8560280116893024223240) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056439) (lf 1098979471933276216) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 1135020366734786638) (lf 1826977) (lf 1826977)) (node (lf 15369609413) (lf 117661569302606) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044900) (lf 11140382740) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 8707854105766852788298) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 1400973) (lf 8264952078723155656732) (lf 1400973) (lf 1400973)) (node (lf 12322920488879339913230) (lf 882810542271004722) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 13556596772) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 1597475) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 119858445107246) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 9126969352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 8560280133385698639910) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 864793391090106426) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 990868890009763852) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 13153894460) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319069) (lf 1008923977362178134) (lf 1319069) (lf 1319069)) (node (lf 14564253893) (lf 138553498501216) (lf 14564253893) (lf 14564253893)) (node (lf 16846250155) (lf 120952453562388) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 9003074085033454960744) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 16040452239) (lf 7896071240443822080028) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 115461539381308) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159669) (lf 6789167522324991524902) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570207763) (lf 89619862323216) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 9297996781644673400884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 7969741112153366380552) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 120957688315946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888187405) (lf 1135009371618508858) (lf 18143888187405) (lf 18143888187405)) (node (lf 516155) (lf 9298077853035035983936) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 9395732492) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 15838576700) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 7084252365015470014480) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9127583752) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 990910671452045332) (lf 16980484331) (lf 16980484331)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 105015306240020) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 97860561813540) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3277173) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 138548935098396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 14093639762) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7231952430489609371686) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 9298122882434240004148) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1098953083654209544) (lf 1827031) (lf 1827031)) (node (lf 1153060609204256988) (lf 127555295051826) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270359) (lf 1080976071694614604) (lf 270359) (lf 270359)) (node (lf 614467) (lf 123158993305676) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 93461307228180) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 8560280149878373056580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3195219) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 9664659472) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 1826852) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171752) (lf 491556) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 3441021) (lf 1140973575) (lf 1140973575)) (node (lf 31339638579221) (lf 7084387489496965791790) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 1098993770618060882) (lf 67626206978123) (lf 67626206978123)) (node (lf 66527500640313) (lf 8707745999584586399782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139169) (lf 1008905283517022260) (lf 14564139169) (lf 14564139169)) (node (lf 32439015923739) (lf 918834387595395126) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 76968230027276) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 111063023042616) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 15033720928) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 13825409102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 11408850964) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 127557442535506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 1044940128856637490) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395719213236274) (lf 15570108452) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035172900632860393480) (lf 819744752043212816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 138550143057966) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 828737101985251336) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 9003056034351061729318) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 123157785346106) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 6567788564747913576460) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 1062957271447273532) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 1080983768276009050) (lf 1319057) (lf 1319057)) (node (lf 14564253833) (lf 8265123247394833252438) (lf 14564253833) (lf 14564253833)) (node (lf 68726792478797) (lf 1044942872669356052) (lf 68726792478797) (lf 68726792478797)) (lf 3227955))) (node (node (node (lf 5033271307) (lf 3539303) (lf 5033271307) (lf 5033271307)) (node (lf 1581231) (lf 864776898415689756) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 13154902084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329300533) (lf 93469628776486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8265006135112823734324) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218701) (lf 9002758780282980319240) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658419772) (lf 9003056036550084984874) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 12886237248) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 117660629778496) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 107761535320076) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 1044956066809086012) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 105012755857420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1099005860212703252) (lf 16175177957) (lf 16175177957)) (lf 3244349))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 6912663591) (lf 7527082309176361648144) (lf 6912663591) (lf 6912663591)) (node (lf 129207314784459) (lf 1004410478438940684) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980484325) (lf 909818389160312868) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 1974417) (lf 8265060165114212745244) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 1044942878508122180) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566708) (lf 9002776811174164250662) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29139004465157) (lf 864776894858919964) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 8855355988668131672116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197264028) (lf 9002812823478508863496) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 139105067245789) (lf 11945869362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 1008911880586788928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568160) (lf 138551351017536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 8117477196528920117260) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 111063828348996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 7046897703) (lf 864770301345923088) (lf 7046897703) (lf 7046897703)) (node (lf 59929625468997) (lf 778260) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 1098976173398310948) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 3424633) (lf 10537246859) (lf 10537246859)) (node (lf 133603213615283) (lf 1008892086491807772) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 14967079004) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 909818389160493094) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 11677319203) (lf 1761431) (lf 1761431)) (node (lf 8120705081) (lf 837769594302578742) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 120955406614536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 9003056040948131495986) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 13826023502) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 118753161674772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 127556637229126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 6715425576528734748700) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464460) (lf 14966636582) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 134148203708452) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 864786794020339758) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 76974940848136) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 118758396592166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118759605059720) (lf 837769597188259894) (lf 118759605059720) (lf 118759605059720)) (node (lf 102816351084699) (lf 12214796342) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1044912086343385100) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 129754720993336) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 14362280022) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1044932977064558612) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 127558113624156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 8264979100320919928860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 12819300408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1098997064119549988) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 927831143100301328) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025331) (lf 7896026217641687826484) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555702301) (lf 990866690986508296) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250203) (lf 1044928579018129450) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 13087752250) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 1135009369001230394) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 8560036924712169029644) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 945866977925742652) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 123158389522528) (lf 1335331) (lf 1335331)) (node (lf 15638143113) (lf 105012487421960) (lf 15638143113) (lf 15638143113)) (node (lf 13429788193594314408012) (lf 14093533204) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 8855247882485865283600) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 945860934504169484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 1062940778772611108) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3441009) (lf 13624369291) (lf 13624369291)) (node (lf 30240126951443) (lf 8043708243428550230044) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215151174) (lf 13288333382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 7453286337776762372134) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1243022085866012676) (lf 13087506460) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232406172) (lf 8560117987306438590472) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304224653533) (lf 107764085456946) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971467575436) (lf 105564055994432) (lf 87971467575436) (lf 87971467575436)) (node (lf 11806492703664705568800) (lf 1135012667536113728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927751) (lf 127552744914956) (lf 7449927751) (lf 7449927751)) (node (lf 3440913) (lf 118760409858116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 7046733833) (lf 8265060158517142978576) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 105015306240036) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 972878680487821348) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 7084360467899201519662) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 189124053770326) (lf 15571083368) (lf 189124053770326) (lf 189124053770326)) (node (lf 16577650871) (lf 990883183661121574) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 8265006136212335362102) (lf 12953526453) (lf 12953526453)) (node (lf 1013431976714764448) (lf 9002956938666584981512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105583) (lf 990893079265771576) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1008919579315667022) (lf 1319063) (lf 1319063)) (node (lf 11953940561512599404548) (lf 1008918474770874444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584161893) (lf 801731996492808212) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 127556905664586) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 4765048839) (lf 4765048839)) (node (lf 15772115115) (lf 7600869292068403839004) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556295) (lf 11409285162) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 1062957271447273508) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 102265520676922) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 113261375242286) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191345281055680184474) (lf 801715503818244104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 134151559610406) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 855786745484361882) (lf 105565599039546) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 9395535884) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 9003002001051137835064) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 16913031292) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 138553095848026) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 111055640952852) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 134155988795496) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (node (lf 16040452267) (lf 7527136358968959959068) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 1564732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16309182643) (lf 1099005860212703268) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 981891930814890000) (lf 1204243) (lf 1204243)) (node (lf 16376045746) (lf 102266661453876) (lf 16376045746) (lf 16376045746)) (node (lf 12839366271999406604316) (lf 6789149491433807593480) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072701) (lf 8560172049193664806954) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 8265060184905422045248) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693637) (lf 97865930522636) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 14496235580) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 138549404860536) (lf 417827) (lf 417827)) (node (lf 1044953874094915720) (lf 122604673794056) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507057873101) (lf 15838576660) (lf 132507057873101) (lf 132507057873101)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 8264961079325340647440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 1098983321835044876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 11408850980) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 92484965266054652776169490) (lf 123155772080156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748119) (lf 14966931530) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908639412) (lf 8707664934791293583398) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 12080578612) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 972852292208787464) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 115460666966066) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 120956816408716) (lf 963882481382768716) (lf 120956816408716) (lf 120956816408716)) (node (lf 1597507) (lf 927853681478058060) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 8707854071681992327180) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 134153572876356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 1333122668064702472) (lf 119856431841296) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 121509793849485) (lf 122608700391460) (lf 121509793849485) (lf 121509793849485)) (node (lf 70926084186217) (lf 107756703416356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758603405) (lf 3375485) (lf 13758603405) (lf 13758603405)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 16375513183) (lf 1843417) (lf 1843417)) (node (lf 66528306077785) (lf 107763280150566) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139159) (lf 864790095440904244) (lf 14564139159) (lf 14564139159)) (node (lf 67624059232307) (lf 112162400469046) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 9003001974662858768392) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 107764488110136) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 14362894422) (lf 1269911) (lf 1269911)) (node (lf 13758931077) (lf 119860592590926) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 990883183660941332) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 9003074068540780544074) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 11208302727) (lf 11208302727)) (node (lf 1941675) (lf 8855247889082935050268) (lf 1941675) (lf 1941675)) (node (lf 100949364644899552838074382) (lf 12819251250) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 14093533220) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 123156241842243) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 990866690986377224) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 8707854085975643488294) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 112162668904506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1044912086343516172) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 972885277557686332) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813393) (lf 1080981569252753494) (lf 10805813393) (lf 10805813393)) (node (lf 15637995717) (lf 16107110512) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 127550328635412) (lf 15772246187) (lf 15772246187)) (lf 3506479))) (node (node (node (lf 1187977) (lf 3260771) (lf 1187977) (lf 1187977)) (node (lf 96218744414351) (lf 8043645193033766928412) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 127556167467068) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 765703200144965670) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422740499) (lf 1134996725959720976) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 7527136372163099492404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 8117315064743311228936) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329235005) (lf 127554758180906) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 918839888039215168) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 113262583201856) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 990868890009960460) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 16375513148) (lf 3318163) (lf 3318163))) (node (node (lf 3557072901) (lf 85771570872336) (lf 3557072901) (lf 3557072901)) (node (lf 50033081294923) (lf 14966390792) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 1044953867785797652) (lf 15906726093) (lf 15906726093)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 9297996761853464100880) (lf 3825524773) (lf 3825524773)) (node (lf 42336231399437) (lf 12818284564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 882803388063301668) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797105876965343236) (lf 3309941) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 8043744272225569259548) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 14966997074) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 101166210285606) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238822162438) (lf 1080971123422527516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120639543) (lf 8855446060660679245876) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 107761266884616) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 129754318340146) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 112161125761100) (lf 270351) (lf 270351)) (node (lf 680003) (lf 131955086458956) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 97859890610196) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8707854102468317904964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 138548129792016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 122609640030244) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200723052) (lf 118753161871396) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3506557) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 7600896323561772761134) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961290) (lf 630578715964833800) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445950943320) (lf 9002893904764476096550) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14564139145) (lf 1080962874132037667) (lf 14564139145) (lf 14564139145)) (node (lf 67623924949035) (lf 113261912113206) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 747674506507747340) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 115461069619256) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 15033983072) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 8265123242996786741326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 1044928579017981972) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 120960775323736) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 819740902141902876) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 105015708975160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 15838576676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224988445433233416) (lf 878301992559493136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 6863008549512073887796) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605901) (lf 74770817515528) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 828755793951522858) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 131953878499386) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 747674507984289804) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 1098986069003108412) (lf 17249050849) (lf 17249050849))) (node (node (lf 1581217) (lf 1080983770423492698) (lf 1581217) (lf 1581217)) (node (lf 15637995657) (lf 1008926171352268890) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930637) (lf 1062957271447273492) (lf 68727060930637) (lf 68727060930637)) (lf 3277107))) (node (node (node (lf 5033517067) (lf 3211625) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 9298023790048298139676) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 13154115652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 7748398214159633039398) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 8855301945472603127860) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890863261) (lf 765686707470549000) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792889672658288700) (lf 828760191998033970) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 12885450816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 119859653066816) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 8117450174931155845132) (lf 16443613413) (lf 16443613413)) (node (lf 3457287) (lf 1098999263142838332) (lf 3457287) (lf 3457287))) (node (node (lf 3691372583) (lf 8264925050528321617936) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233316286277107722) (lf 860280996711710732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091597) (lf 765703198936973348) (lf 139104396091597) (lf 139104396091597)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p30335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44260ee8140a20f1b841a845298a2214a2882c6210c3e1582881c37f024a0c2a664c869114f22a44534cc5815a065a65fccc5199205ec0be8cbe9993335c0bb8cc8a203166c2dd4cc599a233140bc8d18a1ff1cb439a8712a1fb0e6401d810f21760ec2240c66f090143ee0af80a7031d43e63ae86010e2943de28e86ab0796128a87ac1e1096e0512240c103090143ce3ae904921be1582878c5110eb6149482a838c9b6f0e942eb85609acb36dc6b281771d5d43be28c84b703c21d7c29843b980860ee21a9c37d06a543b60d681b7028143ae25b81e10a611f3e40087cea1d34374873c1d5036e064a872c16906a9438e02b821aa1c3146c28e847ca1bf168c2cf8744853707bc14d50dd83aa05025b0ca9b16c20d6c5c250db8dc20d4a824c75d20910e563b08394a1b30e9c24050d7824a0c4286ac1f10b36085a7fdc37b03be0e523e8cffb0fa1434e05f826886ab0df41aa50d186fa1b841aa4d9782c206526c4c5c10b8a3e2a314c62d0c5215826c1c489095d35fe0f6807b048914d63b185349af735ec6c18d7f083a365a6c1cd7b1b12106c6c14d89884235ee6c48d87084e35ea3c1ceeb0f05433e09384a09feb0e742e28ff5218d3e7e211841f1f3d433601b90c4a19706b40db8142a1930df4330866506a1431e0f6807f048943162b783b28f8f10ac2b785c1073207b403d8037048a1f1c1d9481990c62062861c0f500720b7c80a90c1a01a043a85fc8630f3d42f632786490e8942ee40d87a190021e82436c54f0aa21bb2176c75b06b60dd4432886d118a21bc3fa880b209a3f5c145831505d93f862d28fe0a1730dec3b381e5072942de3b38532a16b1d8438c50b38c260de405f8266a16318fc857c8b911762232856c74f071542ae28887570a4d42a62b6802f205d429e2b686f50bd142962b885c103da01ec0fd824321473bac3da50a18cb203cc087829b0fb61e5a84dc7672135427e13d808b01aa104a84ec07f04851f6e45887daa13714640f28534a133077484bc0cb01d9052e0a58f950ae63f420a5c56d0ade3e5a0a3c147035e052a84ac10309090be61bb82f8a09f0dcc82743af80620eba10cc1f100c609cc10c509385fa3f82848c0870821423e0b1815f08212ede23b8bb6a11b14747f4802902ba0712845c803211323143e850878366070c076508590ce1e9e45d87a6a107049c0a450818eae1444308845520ff190483ecffb106141ee36e86db0ac141e62e78630a0ef07c410c5075810e104a7f0c1f11fc136466c88f9520ca3e1a6c8d075083e10746c850759f6210ac6c250738442397a838cd1f1a561074690506f86f60e52836c57b0b7541ae0d280e0a0d31b7c27d8718a0cf05542615065884a10746be50638c261902830c61303fe09a2231c51f01aa118a82fc0870829417627d871aa0b7416c7ca84291b21416e213842d1af941666c68fc908563e4282bc51103a6413c29390559016414e437886ca0a30ddc18d904f83a60e3a826c6d702b60d0a825ceb704423922824c61f0e89411e33781030561066632f8692832f065c0d68198a06b150c81a85e8a08b03cc08850438b22013c1e15041811a15542a9854f04a60594014503f8f6e1e064598780a07b220c3dc503b8eda204281cc5e5206f150c81ac881116221ca819c6f30d0907ee0f4803503f540c62df85e4a05f07a4816c2db03f540ae2e085e4a0531bd42f3502783aa0512812c3af0bd2408e40a88839146220a810c2db203b1bd434247c7a03a1f1a80fc1e903f520a6414901d9162204280dc57300760eca80cc55d0a920ee621e83b8a02f03d408850158aea0b7c0fd50138d5e04c425047af839a06ac29287af118a2192808c39f0cae03d4239500f822240363dd879d91121e72805c6c70fd2231445250098dbe1342803c5190a69400e1d290028bd7166c181805f0435179e2f585390bcd40162df84210bd1400e2eb809108254006374835088c718bc231471d8a3e18bc233471b8e361cac38e4fff8a3e118a412c86310493fc67f887c69ffb1ca432088c31ff723144454ff9916220a240ec3a107711db63b6881c905b0e844164eeb91621f1a003c0070006170412148418b8216fc77547738ee6210243fc43b07711dbe3b7887e8fbf1dcc3ef481f8ede207a7fbc2551c2d3fd61fe8ff38eee1f327f8c8b111013fbe3a58640905b160c1dc47778eee20b23eec7dd0f93228c3e44fed81ca3fae435879191261e427f4c12b025e00a2096c12d025200a27f3c123024200a27f2c6df02c613427f1c0bf01c53f86031821a8efb1fd446288b6871b0dcc1c6477b8c261d5c28980bf03a2149c432886b0efa1dec42887911122130c07084250c7d1a5e044826d04a51a4634b85490d213f7e1908325062e2cc251aca3d147212a451a4f03835e06dc0ca4eff82be058c20a42d1874a0e841688f6b08563d4a168c425083e3d7215fc2d1057e3bfa15dcfdf05760ae41668e2085773c1c15d8e3c857f0afc72382bb1e19386e399872b049a0d52168ce1b05a20ae41668e26857f0afc16a8e1c9dff3bfc70dcf03058a0b6c70d4f039c6a0b047814eff9c523bfc1648f349fbf3c0471682c11e553f7602d805f03893f660218fd8875b0e641d64fdb9fb63f74015802f1a793f767ed8ccd006a32fa7edc02d006600e46604fd988660ee27ebc1d30715) (ReplayFast.packedGroup 6 0x114a8c2c1b901d9460e0f0852ea303055427186d1098545fe1178d2aa2fb12dc297517b8802134a8bcc077213145de27e90eaa2eb15c489a903d0bd110162028092a2e710042315171878a1182321c73d094518f632187230c7945be0e5916d8eb20e328b5c7931015455e2809156a2d31d6c1c6510d8eb644328b3c14722cb049419851638182114a8b0c8890c81457e30580b1089542160c290850a4d457636f84d2912f203444b515b83c614ca8acd1510a51455e0ed8532a2ab184432051538a4e45468298894a29f20c43c5514d8c3a09a28a5c59b21c5452607191478f2a19023d4c7910f5145163b98816a287107c72451418e0244fe43e8866a27b44dc89dcfeb01c544e625b913383c2401a892c1db200d44361c690f39016414c29350d790e62192869c05300aa0712866c7750efd43162bc85ba9fdb3fb489b50c3835621d285bc0e10c7e1e563ca8896a15b188c23250a18ae6449284fc579220142763118650a0cf0f14251505b8da2226282cc0c101c5415e3a684e90a494146444863ea093040c33782b2a0671bfc2b68700a05f07c487947af8a221eba812c39920491dee26c877aa04307c4899501586fe435a7fac1ef21413f8e1d2909e9faf00b40874f9f8ada40ca466c5752041232e1b990569193416c82c48c78a364432462c4251f3d230e21590cc91771b7482448b980fe3fd245ac37921a522ce28c90b691630dcc85648a983d2430a451c39921890ebe1cc83ae913b171484e48998a26419a449c039202922462ba902e90df1d6c828429783de0a5a1c7c373071d099e1bc8266848307b4120424583da0912121c1ed0485218e0e78fe28a4f144429343bd87360ef21e1c39b07850bee1bb82fa84d30de4134426386f2098a1fec39d07f90bde1bb82f685eb0ddc17a434186ea0d02132c37904c908fe0f6823e853b07bc14e429983de0a6242cc3731fad0e2e1b9838a87130dcc1c4438786e60e1a407c03b07590eae1cc83aa87670e641d94471873e11c21dfc39b077d0f061cd83c088db0e7c236446f873e11ba261c5130985114e28b8452897f144c25f480d901e20323fdc80f0ff51fce40787f28fb3203c3ec4795901e1e520d5c86f03551eae43787aa907321bc41c480190de21623c9c86f0f25047e400811e801b200400647bf90021efa3c4c8010f111f8e40087e28eeb218c3ba478790c61e1a028c89300a122264498890906f224c41b47d591261f523e1c8930f851f9e45487e6908b22a4422487d917622e2429c8bb10a51fde45d87f690e723144394851918a2142418c8c510611fd646287f48fd323143f4487b91122272430c88910c12136444884c8fff22243ff485f9146217a415c8a310551ff645187fc8f0b228c3c2484b9166212a3d8c8b10f611dae458876a907722c441d472991921ca243cc8cd0e5121de463872890eb232c394487391861ca236cc8b50db1197644c865c8b2721f42c9454390ee150a3d9c8750a851ec643985428f4721ec2a1477f90f2150a0d5c7b303551de63d881aa823f1e8c08f40518efe0142006c77900191dd63ba800c8ee31dc4006476b8ed60032816c1e90ada40b21a1c37506850d161ba83448983144c260448f8a2a123a249c5150925124628a849088a3145c22844578a2e115a22ac51708a90fee1ce83fa87ff0e741ff43f9873a0fe2239c39f08e5149628885248a471444291487f874221fa88cc51b2231444e0e99112a20f0df488350098a36402229ac5190a690e561bd8394a1d7146487550e383e2438a1dcc3a10771433e28e90ce9b6f07cc6db50db86fa436a7fdc32f1ff5424e2d29092a26f0744855504f8eb6413a863c5c5218d423e1d2908ea1230e9484850958cde425282fc3a520bd406e1cc901aa26b15c40fd504d86ea413283ac3a520e9410e1cd9042a033010c80c500186fa40027f2c4fb1fc909ee1c0827a88cf147c2334fd9874a3f62266c51b0999105e1d2841688230e94208440f874a103a230c51f08c1117e28f845e88cb147c232430d86fe0c32188c37f06210c4e1bf831288fb0e9c23e435786fa0d5a1a8c37d06a10d3e1be834e843707c410d421783e2085a10ec1f104391a5e0f98696855b07d415642b183ea0ac2242c3a7090911fe1d3847e842b07c410a44a58a3a1292251c51d0945128628e84a086170dfc185430f86fe0c3a15ac1f505690abe0fa82ae856707d4159425383e6094a1e9c3a307a5104e1d28412882b0e9420a4483874e120a24ec51d0939127e28e849e8a63146429844d58a361352268c51b09a1133e28d84ce89a7146c2694eff874a3bfa297c5190a5d14b628c852c8a67146429951178746445a888c4b5222143861d390e0a0271474809504783ea411a2f5c1f10bd544ce7f0821b0b360fba10cc5a5043144c601d83b0a25f0444896d0bb076144ae2bd85bb2253154434747c191521f02423c7f110de211a3f6c8a90fd9449e0b0818ea24b1a0c1d891239032227a890c0f321f91e7e431879f0225447e0c781630a09447685f889e90ff160443f511b8bda17e42b0511982d6402288bc0630b4a0f4a88ac1f50dc21b6c15a40d181a2033401443b187320ec200ec553003a41da889c5110eb6149270dc1691c3512061d38480a223049c87b510f82a6060a886c16b2217031c0e247ad901e1eb2878c1d321e1)) (q (ReplayFast.packedGroup 6 0x161e6438577188108769718c45043a306498192a925c2324c6438bfb009600f41bf8381042a085c97c80190a9e161c62e837d0702094c628901f18ee1ed419a8eeb0eda431c1e08c99089a104a983c0f502f60442982c54f0c194c0e62292e31832087411792a925f22fc45f5912117cd4c062bf868d0aae183297ed2a50fa222d260ccc19186a08741bf8381042e154497e52ff8afe1c4434652fd86fa0dfc87e80ef01e60ad461752fb898a11f260fc5570d1d087660f82b7043a30bc60c82c31865307e15b92fb05820b1c60f4beda5522fb297dc21d18ba08bc9548beaa5f30df41bf8381042a006c15a8551042d08761be837f07020abc15685510036087297bc37d06fe323495e8c54a5eb021412952f380f6027a978c37d07024bbe2eb809104a54b8e622837f07024b8c2a28216a5db4b7462252eb805e00b460c52e980262072971d2e318893f5e88e8fd688e311c4973c77310454b9628b80c503554b8e1bf8381103a003c10a52e186fe0e0496fc5a500c6087296ec37f0702435296dc571203e40f480252d9803202e2955c3b32556206a96bc58b07794b56262905e87ff01fc2e283fea5a70d6c1b48b62a5a3160c1dc52cf887e2072966c3e102854b2e331868ca59300e408752c786fa0dfc962c1030cde0ad2961c5cb0c194b06021881ca57f220c2f140038006001412287dd05391f863ec88788d07196407987e1063a043c88e8682a57b19941574af586b62bd295dd1ed01414ae603d80a08d2b1bbc34a4d7f8b8235fa95bc7110d21211e42386a49493292c524835d14b14ad635b8b16a567012c1e152b18cb603e423852af90f61eea3f0c29b0fc242fc08752ad821e1e743dd901ea5571efc80f52a986fe0e04953c05704294a96309863ea5470dd43698872a49306c40dc9248a5431d648d0c1cf23414a7e23c84a4a3c319b48f0529d8d3e0a3418c82f6a5371b4c38052999b963d2416f8e2ca52f026c0e48184a2b71d8c8ad52958f2e043a949c12702854a460458081088902be05781d703294a3e0b686eb09a14a3606380c9005148463af9210a51745ac1c7528982a61b4c1a148b383ca22ca943c60b0e314a163568312a5071364940c3f71f5949fe0ed8530a4fb0744902527b83a214a2352c6a5023a0bea93cc4e9030949de3df87a2a4eb15dc1d8519b86c6466a939c7f310e149c6096802905420c3a937c4e317a945562d99154a4db04c42524fb58d3a1b0a7c4cd7b118a3e242158fb4a4d7040407e81c4954b139427384d9154949a627284e71539499e1978140a4cb0df40b081c4a433034c3119218a4c705841aa526182c6101c269525f8c5e03542324405819e101291ec11d247949763fb8804a4b7422c133516983a645a292cc6d7232d495e0b090daa3eb21cc8fa506b83921e4c3d5906aa4ab3fac070525382c247f2928c24706a9493e3b984728ef31de4070524ba496059c156524ba08e492c15751cb839a472a926c6d10e01492e33684d0a49302dc0c75247851a4132922c1310945490e09384a2a2831d348a05241874e0e94267523f82c2064a91ec6a505f148ee204816b09a548de2009236a473059c0e2514fa29e038a91bc72b0e5e134c0dc8ffea46b46640c2519b82a61b4c8cd8184a467049c83352318372134a917c157068548b63c4881aa4571dbc409522983b647128f1c37d23c5489e89f8524a44b346475782211c8145ee36f917aa4470f2423052219d6608847224265a112099290fc125028948763af9138a437151c2ab8692a3ff09348ff52198792119290bcd2919c6088c6795215896211f2909c57b0d25484627e8532a41f149c7f591cca41b058c904520b90a6219a904c1d50329481e1c681850f56202a8bbc75f22ed481606080e0a4071d9c89c51b9a3720ec28abc75f22ad48060ae818ea3ff0aa401446698cd21ac28fec24721a1471e0a991c6a3f7184c83087d10c7d47e60ae815f0051471e1b191c6a3ef058c0ca47798f221de2419c853106547d6445863ea3e7058486851f18b061a4a3bdc15b0dae1dea8f7c72d0e6a1c628f6c789110d365e05b860b1b2e065438c815f0dba47ae129825aa3d31d3c1ae91a0a3cf1a9c3a251e587ee187422951e38dca0d4c8f0c6690e89477e30e8266a3bb3bfc233477f9016414c29447778eee1dfa8edc037014147662ea8252a3af1ba41aa51d58dbe13cc38c51d38f6a407a8e8c0bf0c2642da8e7c15306b606128c6c3692319469e1b191a6a39b02fc07051cb89d21d3429351c990d622243c88865211202fc3099063116a08a407151c78da60d128e2c7630a65470e3a791c1871a46fe38091bd90fa2012886c1d32219467e3ac919ea37706948d051b98f7e206a8dbd0890f1546d60df8140a3671b5c1fb84c2a363031422a51af8dd613528d6c5fd0ac146ae05580a3005146a628784d2a34f1b4c0a9837509d21d340e6851110ca219c3fa87a710fa0d141a18183030a1c0437f903300f6170432c80f3013617944408eeb0fb61ec4121829b0d46186c43951a5824a0c3a8b1c61122c5468e05f91a1871a45ac070519fa2de467644b863ea3371c048ccc7ad11811ea60c287a901c1465e0ad84c2a32b06c40df8142a327166c8c8c05720ed45068a08526a0d741ac0c2518f8b3641da8c6c74f0719462e3b19138a313058c26951878c22) (ReplayFast.packedGroup 6 0x2fe41178c3e97f331a409f8bf897df30a461e803b0ad20ec440d87a101ea43f416c822d18c208bc09f8c2901ea2fa496482d917dd4cee00083b0a6374b4498d533988764472449c1e91126428c44e4c6587c604fc63248478e2a1422248c84709214cde17e8330988f324428f851d222e311a3c0c7810f314cd63a087310ca1315e20d8c56a66704fc1f4533185fa0aba997c51b0a3e10cc8484fed83a23fb2996c0f90cb63092995c17d01414ca6271932789d22f2a915d22b07654c9617e8214a6471e249795321812a096a98fc1d30eb60e3c82a9112a45b48b41d9514183a245020fdc56b03f54aa6968911d8a3206d40de851b2551405e32b911d202d4b3e0218581259d4c6e021887f26354c7666486c6a6371ce439885190a3610f438a8504a49f03d492753198b7e108425d83f897e32fc440d53178a32146c54e8bcf09ba2f5298ac32d20dd4c4e28d851f262302442eb8416a61f1994159530d885e4c22985c6ef0a114c2628d851f0822103c008854710394c0e28e851b21294bde087911da23a1a128efc0c523bd4bd60e692d50a4d4bc685d810aa5db12b4975c84b10254b8e3ac8611039e45868b0838ea5c31d5c89b92d5a2a21902963c759071145868b08808a55f46f437f50e18cc64382954c18f0a0d42561d39094a4ff146c28f926d8b96103a381c74d0e05481e3af850124fd46ee275809b03921d2c1b491bb240d47a654e91c189b62a528c2c6eb02da0d52860c74f0da2470263ac56f18e940f666486c2997b06b48c24cbb8b3630023fbc7f7068511ce088847310761e5a644c73d0ca1320e36f84cc98af12ec5cd4c5585b205dc626d00f203d31262e58412988b177c2da4c2d83d2224a615c5d7082930861359076983b01f4212809e983704f409b81c4982714140b1850e98230b246e143fd80fa16fc1fe4c0585ba32ac0bb889f217e405a600c2fd04352ffe07a8bf087fb10941fe4bfd85fa0ac2421c84317e31e840874beda18244d2599c127093d2b2621583b2955f1cd43968aad8d161c52523c6af24d91ff61e9805907e50dbe80f836f0ffa1ee23efc24d02d20d3a14bc0f905820a7414b901e8f9700e419a80f3048a1f2c77587df0f6a0a7429d901e8f471d6c293479f8aee00f480f42978fb61ed2102c1eb040a081c866423f883a304a105c1cb240d08266378c3917e206cc0dd823f180a30045fe818f007a15dc16080f3203e1ed43de87bb0f721efc3ed90bf10321ffc441820b05de082414e8653052e304c2bf92ff0d1a3044377817b06dd0a5e3ed8eeb052e32f420e83b2841303cc0888335197a2ffc079839906fe0e041bd817b06c60d6c608869518261c445998ac90526082234ac41d0b7e17a2104c21d03d60df41c08208841703cc1cc8a47208a1a5419a820b17fd1a5610e837d1559082e10e81eb06fa0e041bd829306b62abc104c20b04121e8c3b585bd00f2094a11fcc3917e208fc610803918aa0b0412c8c890ae2407c3da8eeb0fb6312414bc0f3043a0cd42e0879f052d08fe34a8c57007a15dc15b901f0f6a1f6c7758bed047e095460d423f866a3074120823f0a82308e005829c983b0cd412c8c2b0b823074122800b052d30760ff821c97db00f42bb82b7203e1ed43ed8eeb043a03cc6228335052e0a742a0879f83fe090234ac37d0f3e30741608aef066a1a523cfc577007a0df41bd82d915de2bec1ad901f0f3e1ef234ac577007a306c9788bed189a308c61585bd0a8e155c20e901f0f72220c85385e90d2a30b263cc80d115d2ab61c081ff1559318e21b92d4984b0a743f187a2982f1d541c74c0f884e228a56fc5470aae1a32523c37d06fe0dec56f8ae106b6291a601c0bf039e47a25fdc363169d2fc661c828b043a2fc42bb857518c52fc610e8bf117f6303c60b8c79043e300a607cbf117f62ff401e82df258e303c10e81eb19052fee5fd8c2498d7087c6354bfb97f63212646c013003e02e2642c21d043e319a63ac3b3204617925fdc03d06fe0dec63a8bfb06620adc9564c7586fa0dfc16f8c750ca60ad407790fc98eb00f496388a918ea096465d88cd255e40b25fdc0ef17f5320e641889298f30df41bf8c6d8cca0b9c1574bf1851608746028c2118f231b41108bf0990703d48604c63a5ee3234173821f18c52fc60748bf098f30adc16f92f698db09646448c6d00724b1c641837d06fe407c3da87bd0f761ee477590bf10f6220c6558c8d0cca0ad4009801f202e05c40bd80b9190a106421b8c79203a312612a8c48a03b17042f48363218d32ae32b901c993312dc2874c4d86fa0e0497a4c4584aa31325f6c37d0702173497a4beb87020dec144421d843a32ac61c8c45045e4aa497c8bea97cf40f42f2421d843a2f9c5f6843f0e861ccc976865107020dec96e4bed9932087462292a9210e0e041bd860305112f9e63e8c39195608bc5f38c39195615ac62292e1203e0b045f652e1987232ac2b5821d08321ef440c83b297cf31149548be718714b76058828899574bb46554003866a000a65ecbff25e2302264ccc4525da4aa43a1873307020dec84386510511324e1c08c8786f6421c1444be780724bac5f34c5d8cc64362628c0f5021d30d637c92da843b311496e821c9833155c1294bfb81ea0df41bf92c7056a199465e4587890e436210ed2e3043a161c2b585691869))) (q (q (ReplayFast.packedGroup 6 0x3e2aa08c80510fa4a6a842c09b09ce4212362cc790d8927d639b872f0a064a1a3fbd41113ea0d8c50d47eb8fee1faa3bec77d238d43de87b8560a8331a241774a7f86be0d8453f49f386ca0d644f94ad1818202fc56854178faa1fbaa0ac03f0171504e3a4919aa8230d741b489f2a81f31e47da540d85b237c2a05cf450d6e3d22a04cf41280f3f1435c8fc0a80b171c3064a7789b629daa01c1d30a51500630590b4a7ff171c9fec6070ac14fee43e86fa81bb037429353f98e6e4ef43008aad22094c763a9869d09524c72919c4b524654fde0818482a7970a7c9e58352a7eb19e451f53f3835a14ca9f7d3ef1f1d4fc62df9034a7df10747d553ed802a008405c53eb8792019296cc00f25b14fa62e0902483130da40c4522789d2489a9f3c24d0125442e3a1874127ba442c9f2c08d27b94f8e53c8b5106c62e329f0c59d07a54f5633282b096a7032c2304a7ba7aa2bfc5a9835f14f52e263a9875517114e3e3aa938ea7bf032403253dd8ba2094a9edcde51bde10746ed53bd8d1243e2390d3bd0e4129b61ac836506ce29b29ecc35304a52ea627584e317514f5e1b2835914d54f569ea8a5706b62bca9eac36506b229a29e9c5cf08254f46041808103894f3e1f683f3096a0f4a9e6c4b524854f1e254811d278d4f2e0db830e826304c49dd8312a79319e4528477d8efa4a6a9c1c51127064d429e3c4dd02aa1eba3fec7fd07d14ee619593b88c6315442ab863090a7145c8d986d710a511d623a8fe4a65b07bc99653c582c24f0e14f8352861b07c40fa830ca7834a8c3698363116e1bfa429c85310ed4efe2ca85baa69b18ac9a653bd874e0e8c24e53bb83ea0e9c3378560a7030c749c053b9854646929dbc2dd1ccd4ed636b815b09811c867f484a28d93198c34946c58d921c8436253b382c6120a9d3c74d274d4ec606b81c4a75f07344fa53ad89ee134a9d3c4e50a45466625193a7093920ce8d9883323c9060e8cc8182a44f489c94d518989f646229d4c7530a514e6e00f801b01ad4846098831283cb07949084dfd9bfa4e6c9d48e6ea75730447308da5059638829d4c2cb05be38929c2c4e906d24e129bfc75126fd4e9e0958482a74b0a7c86d53a3836e0c4a9d0c4d3099a059c86c50f38eb643cc42c539f8eae14a29cec7570a454e6e6fe8daa9e9f1be437a8f4e8de31bc4439539982da0594241539782620c4295fd2bf0f7103767f580dca017402c352539583960da4458523590a620120c4c155246a49320c3c18703360622556c7370e5e2ab29c9c05f0435015602a84a4976713dc3894ba7976612a45d3539180c641da9c7c38b18f21b1a9c6c67917b14e2e3a486790d854e2620e83aea70f408c4514ce1805a33829c2d11320aa21629c1c6d721ad4c7698e8528a7031a7c363537f8c721b1c453888ea6fb075c0c7537b82224de600580a0a6ef03cc14d53758a92151417e8c0100360ad29b9c15d02094cb61cf932c852f196c14b4bed806a2fb23e5c2c30f951a0e16b8682a04b15bc81253698d4e4da2845c1cf2115124608e8490a65701ec9954cab85ba32aa62ac03518a930162b68c04a5fb184c97e5279839a49e28d1c1cf23453fd61658ff49fc70e047f1535781fe4d5a9a8c1cd26a14d260e89348a6e315a489846958ade1a52972c37925c949be26e926ea4cf077c93351e5818a47928d9c15b236547360e791cca0c30de4830529f8aee4dc2944c6a7253d49861b19288a31b13e4930517b83964632461c4f722f50e661cc88c2913b07b444e48598eb621627fdc7611ff53f9628d8fe4a6e300f41d9458d8b161634760536fa6de4dc44ba835b12454dc61ae836912054dbe4af899106c62412955c57725554db603d85c104854dae2628414a6d3157c2ae8fe900520f3425152458d5e49129b3c5950b2e1d129b2c66505ce1a4a610c59b18414d8e34f82f8a6c3091c8c2535f89ea48a29aec1db0a5d4d6e371816308ea13e4268535981821142845c387211622d2793cd01198e34ac8528ce29823304416382df1e4130466088df09bfb37f479382df1b8d37f616482c71bf931ae10e822318d53f7686f8fdd04354d5e0de81bb23c20aca9aac51f019607129a9c1f10746169483d535189ba1492634c4a918d13da69a88427083a3da29a8cf5908423d4a9a7c35906b62952171c28d05c54d363138560a69713c420092370a6606b40d884d30e6e3ffa9a4c0bf24aa44da465c75b11954d1e060861108a94d160f287670a614d0e332868ca683023c2658414a55700f4955533f8e5e1cdc38952398a3648e299ac1d920dd4cbe30892e0a55307340c151cf8396473a634c7531f69319623f854925d12fe601c82df202d0a6e32c829a97d32fa45fc8ca2988f12ec2118a8497f3438464f85a9188e2fe4632848918d21474954843b266a2f142d98bc6a55331946534c69a552329a632cc4718ca4cbc24484d70a3a06d40de8c6903222a4a634c4890a32147463484dd17854cbe8708c9e98cb2fe48708c65188e4b44997533d8b064b02997d32f194e4cf464f84bb192d4cf664f8c698a3a146c2448bc098cb2fa46514c6185ce0ac261fc0f3058e43f261bc32d02892fe65f48c47077616a41f44befa3d22a5a5f4cbef17d230f45f7822f18ca2fda5f4c22d046230dc1f18be897df43845f78bf9045a30fa5fccbef21c2) (ReplayFast.packedGroup 6 0x2122411c84d1045528e28b85130b7e0fe296bc5170a2a4b5a1fdc07d07f552860bc84eea93f144c28a80f508dd21767fc885ca1ef0e841da90f6a93b012c1df546b8a0651aaa4dd0bf0f0e4dea879c1d321e546b62f891ac9857024461554998d56128aa4bd1e1055d52564e789cb0cf224ea94bc155252d199e33586670e89524e35387450cd61292a48c6610cbe1d12a07c1cf0eaa503c1c746e9a0be1ba42eb8354a91f0d4c08286eb0dca11f28a6c0c52299523630e81ff11691dfe0e9877ea7fb17d49fe42f9839e0be2833c3c520ce06fc23242f9a516038a147c28f05f1522e3ab927aa91310342335487878a497a3e8c5b30ea202fc83187d120c11afe3a8927b10d221ac45388890d7e52163938640a907008420a548186d2082a23dc47b09a951fe2e58416a8fb16843a24dfd8b6637f2a3dc1f104f551e60e7916ca6bb13fc9ae547786c20d9c5a75475839e0e32a39c0b709fe065a3f0c51706f218743f08268a8e34a2c070546f824a0502089c611022551b633282b4a83b07d4090812528391b1619386c4a8d7182c38d5469865e4cd23f5c19d03361faa7c4c80710061fb43fa8f8905f1519e39b872b0ca151962db85b920f546760ef8394995f04941894be997d232ba089c759233a0e22086c113000a0432a31cb1515f628249718b0aa5eb1d5c97a463987ee18443a585df09be1b4431c8895100220e426181a508a5514e2c0843b0c194f8e1d1946294e329c45a6836316f52d965b293e284f309e481f4bf98aea2fe2655c56d195530160198c04a1cb093487253bd8aee514a5c4c75117111b6e36d93bca36318748d853b98d524ee28c4c6df23114e5e3579396a72316949c8528982564a228c6c6e7231930960f78c24a3f70de48fd4d978a06365a02ac05900a92cf618d8327168d2ca659e8b2916e52cf618d832716792ca618f8b28a8c716742b054619e8a3a7c1118e2ca8bf3d1c6b8842b1e6d14963a98524a8bb3b2c10f8e5ca8b707cc12d5459846a1f0440354578b9e103aa22c2231b1d3e067598e4504463e02098c13120253b1e72c8ec704463f02a19c1330389362e6c58fab083e3e3a9bfc3c524892ab603b8aac9d5b3de475682231c7d454e5c08a7309ba2dfa44fc177113d41ce75490731c79442e020887ea0e7088c7b9503f80ae513a7adc41b1b093d4e27084e71795227e52e81ff14892096412889e9db735340bb8d689d7f3b8c7a988931b9934d669a8d4a9bbb3e0c75a82231c8d36ce7518e3704463d6a6cccfa304463afa6b4cda31b66088c6ee4d599ad235641118d989db300ec01e8da49dab39246b0ceb704463e4a6a6cd611a9a088c6c04eb99fa639ac1118ed89c973ae472582231f392ab61438aac9a7316cc9bf4cf583c6425a556caad28662ab476a8d39155a096c39b872f0e2a0b9c0ee827f19e934e669c8aad28653b560ee9423028534e61958d390c0e40fa69cc27f0b3d339e6739445045e088476a459f8b3e085a68bcead1a2e088471f463f8eae454c31f4d33a8ae50b267ac137221632f486d4ce59a6633d41118ce499f73b348398d2a99f317143e54ceb99d63b6c73682211a7133ae67c8ceb044633ea67cc22f19f14df665e937ca73b16cc9ce516da2da515e44b94289a6b38dc20f8e3a99ef44646244ce799ee339c1118d349acf355c1108d669d4308ac1108ea0999708947084cc39986088c66554559aae08a46a454459cd208a470651099fce44228dcc79f0aee00f48dc4aad850e2ab267cce0f045239b2556ccf9155a40fe9df92169a1f03d487e4cf9955a4efc05580b1103a5152677c2f105fa0bba674c02f00da40fc80f4cdd8e2a4b4438c4cd9a88a33bc6748cd9044e3372677ccef045a087c67c4cef99de343aa2ac21907d9514e2b785691cd951462b585710aee3e82a27c59f20ed513672f841d1ca933be1118cee955b181c5564d058cae1964682544b8cae1a12a24d4491a36337c1118cf0a893512472182291c055126110822f1d611b162d986c4a88f1a2c3449104a8630d6ca184d259a4a39641108ec6a8873a0ca215445a88a08c41128ecaa88b3d141148e9e9d0751147418ce2a88b08941158e08a8873a7c71682211a15510610a9216a87f189c82f8b52a42f50f490b4e83843e33ca70cce19045208bc6ff4e199c320884741543da87a08a41178e08a87b39741108eca82933f9c0a4467f8cae19fa9fbc66f27ed334e01c8cd2a87715bc87e52db80724b6a760c04b00923b024b7c35b12dd50e63458584a86f01fc3e55083896a420aa1ac4dd173550ce0ee9423028150c60a9820a8d8b1d54362838ea85f49ac23f542d8eb20e3aa15c69f05ed50a63ac863ea73b4e748a8d1510c791dfe3bf904e8a53074c3ad852920aa45a2a13c7590c7550963ac863b112e45b2a11c1af037e03b2247c69d091d2d965b2835d06d2299a5b2cb6506b62aa29ffc0b10889060e369815303051306368815509c613020c1c1830e0146a631691a90d124ffa8d4c7370e5e1c5455686890c512d9e0b391a895572aac1ae836914d52aae555835b16cd50863f382e2a83f1fdc514541d856215747f3541b836e06fc0498fe68fd71fac9b153e58e861d042e8825327ca02240e2508586ea1a7c18c828d10f21fcc3fd8f8ba6c63e260d183429af7074484248c59af63e24462842d0852)) (q (ReplayFast.packedGroup 6 0x54962a983e8aa4718bc1d183a501aa119aa90c16324814a8648790b7a16e065a914c3a3074a183c3088467134d42dea8c8163137605844b381b9029a48a44df90b713024a84a8dc0ad11d14a863ad81d30dae4a844d393632a354a861d183a508ce18bc311892d138e1deca8d50b7850a42da941c62308bd42dea8c81b9015a23a4a8e9229137e074404a816313760e841d183a5138e1d5c23089a7250618444ca84410bb642da914c0ad2a3202540b08967037223a445989812a3a455c91489cf138e0d74950551d87460e9405f80c12a391c7606a871caa3f253c52389b6aa3b269c38e892caa3702dc4ca551983aa064aa8bc15d0325389e0ea926495eb0da414d4a6d853629b457a4dad8016043a6cfcd9f05b637226cfce271b5a0b146cf4e2785860b7471355158e1e1c243a25513865a440a9f3c16927cd4ec61ae929a952b13642738a94993710ac20f8c9a8b8f171c2e487448d5f4f449d8413187961abc0984dc59bf2369c1648dc4aa2318242fb8560aa1f2a645c18bd1270a2f623bec74d09d21df232ec4630cb9307e2a38c1eaa1b107479e54518cc6120a727d451277a393c2b28e4c9ccf399435c8e66aa170e04066808f038954267e795079fea3c72a82c3d30a9e105aa81cdab058638925b6cb6f09522db29a1d34305d1540601d83b2a9ff032c063841288f30e8c1e5812b094211e42b04e339c661adc71a4c23866a308c12252c3886a4b0aa7ecfe104f553ee123827aa9f3073426e8526a9ef38f41158d14a9eb139c31f4ae1863e2b829d4c1d1275142be23490ce8c7742bc31d5393824a4e4a896d12d021948463579210a9e713149fb54f183be51ba32ec65d222d1ede21587b71e1d3c562e984c908293c4e1a992ee98ab199c24147b78f6e370a622cce90f7a026c85f810c97db0b7c5f647b788323114009881d0afa1edc710822f1e39311662a8e211e2e15c46224c559e2a31542128f129e2b10b478d4f139bb23c5262ac4190a9220740088557084a10b471085711e363c549b58f17188b03d462a8f068f6f340c20c83e507c601041ec8e211e3a3c64789882d0ae2162c9d58f21226a1adc3dd87b710f61dbc62286869e1b198c6ecc4c50905370616482db05be37026e4cdc9058e0b647864dc99bb20b046e4516ba2d6037aa77c1c901364742a42c35b22dd3fc62f48ff1218d29860a98363030929260c992d1031d0a6e5248a6d14fe2982106c0b7032907ae3ed81eb0cb203cc3d8876b041a0a6a8f3c03b17e1147628e91e6a8ff478415a520b8a92183241bc3f70dae056c8d9920b10ae067c41b845288e709c483b40e58a7611ca06fc0df033e0392a3dc751100e20244538889290a1b1a9e3c1b30382050a9c5c74f02aa138c105536389b20fdc905514f8182453c9a3520b8a4e482c26153578ea64f1a96ac6e1216944a62a29128a2a3454489b51b786c201428ccd07d23c9450e0b184fb20d209640ca5085864e413a7eac1ff017e184c45a91b701c51d0639b87410e5e4d9c8364f8b8c26364e3ab92d5291526364c68d928f3710641d0879b1b213e268a18e54931b3e5c2158fd093133e4c2158fcc9233172c20a4907888651fc22548b18ade15a42b98fd48ff320741ec854923311fce2158e5e8fdf15e430687eb8a9e151c2dd45538aa6152c2dd47e98aaa15342dd47e58ab61534306479b8ab2152c306479983e651ea32ed0131fc116269229391272d14d6150830a868747e40c74341806605dc0504319824a0dfc3a2901506260cac1a5935685c717042f442e195022e8c2748b9c834f160496141a38866010c05c415982ce04120abceeb0485014618c828d0d3e1b4c3a486791f121fa43f587e5114a22dc45882e305c24e2c36086ff0dfa00e40f484a70aca135c7c587f924c20d0c1a081a50346069c0a6815702b217049b190850fde1fcc31a8589045e088c08587970f361e64441884b0bca139425685350f621dac32e848900a114d629a8919131207640c94535a68a241c4c681db0a693e2e33c86d30e920a3418c87e90d3e229436087e505c21fb411182f68fd70c6414687ea8fd31fa43fa8f8aa84350843fc5055a9164154a1654ed82c6076c27a81928c5b0e043168744a9d7075c0568194a9d317fc32854e78a5a160c29781ad2596539a296c75f09e614b2a73c4d10e5614b2a68c4b5219d05ae0b594d0a28b00fc8a254e5824e538e0ea8142a9c31db41de54df82da1bac1a954dd91820e36406838ca96b0fa4a5a83f0a9b731e436054d98a9a157c34654d78af61a32a6ac663219d419e397872d20cd534e1e292330e7a117aa68c1670051533e0dc845b09a953360f08534a37f46fc1c55483a9061582a65c75f226553261e3862b08c9531e22f84610e7a06fc25254c583721352a61c6df09a948c622f84610e6e48c28d7c16d235d530637186e70ac152fe0658464a97b165c3538560a97709ac9c854b98de6179aa5bc86109dd52d6020881c90531adc5de43fb806e0fec41483b2a96700d444854b18a2e144c28a851117ba0f145df54af8ebe14b242ed4a310ba13b2a56c881200952ae0bb949a87f7145c28983faa9530b7c08642998cb20b2414c54a78a26145432b846c89db144c28884eca28b021c01448a38a26145432b9145114513b637984eca28b451423654a58a2a1444256949f1076) (ReplayFast.packedGroup 6 0x14641989ce803b20cc4e78171074a0e9c00e84d72a62138c4dd9241099a06b43958532803b0d8c4e587490da620cc19995270aba009c4ef80f1292a0acc49d86ff00a222f44a788a70d860c8c00e898081e30adc07881cd039626fc901898081e303c44d489a713be0d8c4e58749106e06a4496891303d6184430a8619071a23541b189cb0e921b4c41b8419072e230437f90332a5619cc81c41eb86c61d24369815306ea21e49e087ad101a1fec33b8185125e4e54341926083530d8c369815306ea0e841d2861d10f221dc3d6887d030a561ca9540f193be0d8c4e587490da620dc0a98375072e548caa2953d125a23a44e381c9017e184c3d781a910f24f043d687d90ff619dc0c2892f216609a4930807b006603c411e81eb25291ebea9383a3074a0e9c3d789bf2696531c22f89d10c1e430a47cc3a511d6361ca9e953891bf025404d88eb22b623a241bc83311be1b4c41b89a291bf20cc47d88de906f20cc47d89cb11be20dc38f88eb15ea23e4a1848fb932a13ac4e748df932a272c41b883311d62bd43aa943111be23e604d828711f1237e0b8883307420e941b1879b1302072c8e185db1b2120de0a981710046005c04a80b9050626043aa835b041520ce4e59527106654eca9984d7106e237c14382831302072c1ad832721e2255c4f285b3271d237e41b88332a66135c1d38fe52a76272c48d87532a4e148c434886b114e222446f8287123d237e48095270b661b1c831832711f520de41983a71fca243c419953309ae530c0dc81b7029a551ca9d89cb137e2654474951d0ea607346bd809b01ba0d6c1af80671302499c49d4833906e1d7c87589db09ae20dc46f89bb138e2654a9e89a7050220cc49649db89ae20dc46f91571376272c1d183a50ea2277c4ed860f0c22117c4d349df93960e8c1d389de93b7265436b851306ea008c1d0801707460e9443a887310a6200444589a7232e548c5a9892d01724194952499b8b663dca4b7c023002e55d2477c61110a5237e1d083a509fa3b4a41bc83711be0a1c4ed89cb15ea1d4ca9388ef24f624c6438880d2109237e4df883711be2bd44989527222621944288995236654f44d3493189b2265246fc8371396237c2ff841902b60ccc1d083a50882111426b899b0a06025457a875512de082a46fc5ff1396549c1d083a511be243c9a884dd10ce1e9c2228095239e2bd246fc5ff07420e942818440906f271c41b89bb137e279c46f88e92a8a24c430889a69263279c4e583a3074e24c44efc69d0d3e547a498c3752a4e4e0c48789258a0642da46fc6d70a260dd44e5952729162194492869d11bd2496a93948b10ca144c4e583a3074e26dc523894f0d3e237e43986110c2655844d34837ab1a26544e38837134e26ec4df86d70a26548c4f383751396549c1d183a509b2148c82988df2ade21d246fc69d0d3e24943bd88de906f279c4ef89131262184441b49df93ce4d8c41b493193ca277caa48930ab1b55144d3899504fe5634308861d126156364f38837906e26eaab6c31d209d20de4df84d9106d4d8e392861113ca277c0e9815b26c5507628f956d01962ab4a0e558b874a0e9c26a8c13099956260e891c8ab0f176cac353ff87420e949ff5587812a1112ab6c3a3074a55b29a8c75326a123ee48988faab0b0a7c1745583a10a2602ac0c3272709255e1d183a70d3a1a7c4ab49d18a2a144c4e8510f850a18323cdc4190046005c1d28285050602e43cd492f86c6443a46fc3a3074e237a492c3a3074e2494523892e92030e8c1d3869d0d3e2402abfc34f06a206b4395906eaacb0a14ab2557d816e065a9fdd3fb10cd55ee3708716aaf30c8446555578c2245b2a93d5572316129ca93418983961d640c4557786d24e2a4b7c96f123555d614180b881f3196c07c557383aa063cab8c1b7028955be307845eaadb032c23352eba5d60eb2aabd557137d55ae3a782f8aaaf555c25489caaad302eca8e5567aa46269aaabc4a72aae26da4cdc91b0a06266aab2c35d1301558e19790b8aa4b0e841d1918b2a495586a91892caabf091c144555d81364d22aadc3f720b5007619683831226007488155598da21d3c37f555787460e9c599525da4ba4982aaac1bd0e89554e18a91028fbb244c496468380661a0a07cc0f9053b0cd414e87dd218d55460b0834eaa9f0b343cf527783d215c42df9277203d37e616d82d91bf12bd6142898094db2bd45364ed38c161102732c5bf083a1792705ce0b1da608847324e0b845e08a470553898ade4e22aa6d03b076148a60dc9228aa971cd438a541d83ae008c00b9257283a4992aa4c4d91065551e27b9532aa8b0e8c1d28b52a9870e941d394c2aa8707440705255817e074492a8526aa8313fc05b8442aa7f364414380b8aa7b0e8c1d29282aa7713cca9954558ea2359a8a4c79110d6149a6b3c0c10c2216cc8a449af860a086a1cac1df065a0e524d4c3a3074e144428a8517135e26a42598b3293ab51541178d6692af255c52389d4aa730fdc4d348eb874a1e6a46fc8df148e23aa4f5c1ad20dd279ea9c89e70eae27aaa9cc7510ea62792a9bc1d9072954d620e8fac922709f44c049019202291c4895533874a0e9c6415531921e13a44df4a6181362982a90c4f52a4154be1d183a72a5b049c25a849eaa570d8c94d552981363fb2a93c3a10746)))) (q (q (q (ReplayFast.packedGroup 6 0x243e3088901864e16cc0ed48fb8a2e18442d983770d3e1b4c7fe48f983ea07cc1a7835103721cdc3cc48ef89e2105a475c9d5198633023d6c31b0f5923a60fa94d905dd237e0fa81f103e61cb43978313037e09ea46ac937128a0d7449a48c586260cc2460c35d28e921e606a862f0f3121de05b860328b521d67bf8e4105923c223fdc2cb0ff52166087817e90a707d418a82e8906f07d40f995509067139c886455d8c161572175c2eb1ff653623fdc1f51b92391a3fcceb51c8e088468e43a182da0e823eec1f503e6441a3d7c27f12511eb64a3948511fd1e6e19786908eff1d5417c46fb80821fe2362c5b30ce51b0e0e684e90a491a0e39a872d13d60d4a33bc62f27a519ce0e9861103b5177601d85dc8cb70b7c6168039201d185601d80f50bbb4bc41d8458f8e9e4abc1c4455d816e516a2acc64b1b21154e3ad82f88a970d9c54445439a0a341c32d8d2e8a4700c4812444f86c62c021d3cd751ee205e46e843a596ca51221d1c1cd0396072451243a183ea07cc3758356872f072c0e488e2872b088c6bc438d839a139c04d80dc863b13a438042d189aa133c36f850e83d707ac1b38365153907ae58c836914a1076e3ac91608313086c90b40f18eb61dfa028c1d5031d009e30991992851007639b8716802f005c02883a3074201dc1f6801d004e154a028c01d002e249400e80172a8e014407889cb2a4e26ec4879351137d014600e80172a8e03c44e58871101a01440c489bb11d2243c4df956926ae253c1ca958280a354bc4db40278bfe4ffa00bc0171329007600e89cb074a0e9c4ef8967139e46bc3a489bb0a261b440c48027134e0e3407889be804f03c41d283a103b63e1c0ed95271396273c1d383a5003a259c8d789bb137e136c02888650da2144c3a489df031221cc30c861511aa005c1cb81eb0aba152c346802683b726fca9389cb139e0e9c1d2801d12ce46bc4dd84db00a2144c3a488650da2277c0c488730c3218542ae854b0d1a0e8c22781db1f52272c00b88d5072e07ae33b86730f6220441d541db87420e8c7c2418986e60de43ee40f1896e5492028c7530a45009e1d28fb280471cd438b40179396005c4e38751004e273c00e896700460144929892c80a305c49508501137e549c26b852310ca20c41d383a5235e26ec8f29589134e50744744023802e271c01389cf074e0e9400e8967235e26ec20c83a1121e138402889bf0a0e0734078871b118a19c401140f1938e176c12b863f24524342028c027139e1d7c00e89670dc2014438c825727e64342028c027139e1d7c487801d12ce1b841d383a5235e26ec1d180510e2a095c12c90d1037211844d383f71eca36140bb8de480a3005c4e38027139e10641d083a50ce21c446c88023921e272ca93896f1302072c3624017803a259c01389cf0dc20e9420c855d0a96008c1d080170eba2bd430090f90e3219c4349953f09ae272c3aa801d12ce1b844ef95270a024f144df894f22260c7481e4027874e0e9400e8967235e26ec4ef89cb0e9215742a586ef0d1a009c07881892a7a269c1fb8fb104b200744b3805101e2243c0ed91268313243c36886ef0a2623ac4e380950312546c1b981cf23a247d449686112acd06264e386d10a26244c496837905a103c6028801d12ce15742a586ef0d1a009c1d383a5235e26ec26f84190046005c0b8850d11be23e405c915b138e06243cd898080a300744b389cb0e9215742a586ef0d1a009c1d383a5235e26ec26f86d10a26277c20c9527137e1414950935110ca219c428887d2ab649344d383692a46260449683790ab221ca013c3a7074a46bc4dd85df138e54f44d383f71f661bd47b2401d93960dd400e80510e9203c448789df004e54844dd84df0a86177c4e3953d134e214c30e81ea8a8703c4028801d004e277c4e58749121e54844dd84df0a261b4c1ba8543232e214440088b710ea4ec44898981125a15663098285138d150e48795211376144c369837507ee269ca91953d125a271c168c61323e9009e4ef801d121e03c420c89cb00a21d242ae854b10661a34a9389bf09ca1a0ca4a86770ce6009c16886c313024a84282958b0e5651a2168c4e50a22235436983752a4e0e5c1d183a5074e177437a841d274e21947b38f6110a221cc8cb858f1b9e493c2a14027906615742a5868d003a01444e5874901e21a0ca4a89bf09ca243c20c83a1004e176c2ef86f5138e0b446b980ad050a23a44c091a303d70a044964027937e243c19995270aba009c011855907421b0c489898104a64a84282958b0e5607ac99a8f5d1de20ca419a82b51e211b0e9d8913f22251a0e4df84e508321b4ca9383a10d061eb47d286c30df51eb61d085df138e55947af468389ca10643699527074a1a0c3d685df138e55947b647adaa4e0e9437d8fb70d8722fc0f5905322262602341c4e5083a4fec9d341eb8a96156488740f1932a03c40f5868281e303c4341c01d121d03c6078801d254103c64ca84d7139601443a486d306ea549c27c86c313be26fc4a78511071a269c341880b10ea1874496891306ba03c2361c9cb00a21d2436983752a4e0e8c1d38a4713a2277c4df838d134e1a0c43a861d125a244c1ae90f08d07414c291438daa4e548caa2953d125a23a44e3948b0c26435a0f5c3a1074a55020d4c3750ea223ba078c31d10b1) (ReplayFast.packedGroup 6 0x98422b942926962772246c41903e2380c75382c908624aac751445790721d3c1ab81f503e207fc130825f285225644d892110a2e4b9422b89d7091a4a8a299c3f712de05c49b785330da6135c0b8896f06ae15340f881f30f4a13c447785db258626ec7538e3b1dca262c4c28261044618ee3a5863a91df0d5c12e81f325ba096a3d2c54d03e215540f989670fca1e0e12d80e90b765122299c4d712de05c49b7835703e2257c4b881cb0c2645bc405880120b625ac27889610fca177c7598e45044650921fbc96f02e24dbc4b2896f12fa0e863b1820b09ae43aa14bc1f103e6096c3259448841745ec402887d0e9e054c0f993b1134a082a04fc8ef082500964b781f503e60e841a8834f136e1b2c395814d035a058414b899112ba2784491831b0396009404f85330985027e42d880d071e1d544f7402586ae0a5c4db895d03fe25bc4c8831b03ea07cc1a7816112460e844f081ad029a0d44395833303e20fd404f825b012a0fdc1b289450a6625e40128e0d137e3bac44086951c0a4b44177402592f207d419987830f4a00923c1c57106ae09740f890c70b8a3bac3da88810bc6407c319802f051203a4679453389ae137429989e887ef072c0f881f3070e39dc7018eb31016431c2b887ab1dd652b40c2409f86660a5c4db895d03ea07cc1a7816112460fd41ab81ff12de07c412c83f71cee380c6af90c70f06027a1fbc297136e25740fa81f3069e0584491825907ea0d5c0ff896f132207c41b289b91bfe356c0be809f1d021e1c1fb87bd0f3e39e24dcc29712de07d40f9834f02c2248c19989b712ba09641fa835703fe07c486385c500fe1f343c389c9013e26e46ae409f8a9a156c01a809f0c1a2684143809b11ed27260f889c79a9205dc6cd429783ea07cc1a78161052e24324dfc1f103e637fc8638e0687ef005443f4297852e0fda4dcc7cb1a7d027e1ab825d03e207cc20c860305120364979809f00fa39ea4bcc3a103ea07c40f98e0f1d2e3a1476b89b91d8a171403f87cb1b750a5e1b4836b12f100961d083330abe07d401281f103e637fc7398e811d0e15c49688e79007a0a5c2418e7e9373005c2af854d0ab6155421b948292f325bc474c8e9126d0fde4b7835712f207fc1fb497983ea07cc1a7816106a21b2c4db83a11292254c4bc88fe87ef07c470181f51d160fdc1638db092f3072c271938b134a470a1fbc1f503e60d3c0b083f712191e9633882ee87ef005c0f88e0303e639dc0fa834f03720d4439b86cb07420ccc4b7855f0a9a156c2aa87a51d6626e475789bb130a26fc4bb94831d4e0fdc7ff8978937f10d421d8ea71d46431c851879e9377072c8e149b9874226e23d2c3a10f4a26e627189b88f4b25bc1d081f503e60d3c2ed825b012a05343d289850e9e52023d2c1f11d5e25bc1d081f503e60d3c0b085db04b61e9404a814d030a0e5c058850c8f4b02549c581f303ea0d3c0dc83510e6e0d5c3d2908910a2453482d897907ea3ffa4b7c28312dd26de0fa81f103e60d441a78735274526d60d7906e8c7718ec92649a9816e26a24d3c357017e07cc12d85db23f6269c4d489b3932a23fa4d4c1d923ed269e4ca8952934b176c990496f850a0bac4ca87e90a9a157c34781f5134a25bc4f78dfd13d926964d288da92df0d5c0fa81f11b3e377433c8dc112de256a4d2c3571282268e58b87d1126526560fa81f12a2526060f881f31cee088470a496f83fe380a4b3c54d0ab607cc30693ed04b5255e175893c929f0c6c8818954929b16cc32042eb83ea0cbc175493b865624a60fa81f12205246e18d893291f31d5c308914724f90d5e494828106ad23ce6b194451a9d239e34c831290f31d74a744357925209fc1ab479983e233ea1abc3570fd2122e24581f10f32518241bc2e9126d1e660f8945c891707c42d49461044e08b47044357862a122c494835710f207c413e87e9287a20dc3cc88f111ce1b1447a47998eb221e40e782f90f5e02ec4d987990b66183c0ed483786ae24a443c88e312f2261c3ab81d11ace263a418c1f503e23a4471082231e391ebe06082f8891724a413e835713c6122c4ce892911f2156c43c80210826246c4c588cb09ce136448e918913b9122e494827d0f5e0d5c4948879106e122c47989b113c6262c48e80c10eb623e448d89710c160d6ca2d80952341122e41b87af06ae24a443c88f911aa4dbc305945b012a249424589870f5b245c1ad896c89174dbc28881d10f5a25e4482895f018249f40a983750f161e443bc883110d604549a3913729160eec24584d7094e260c496d1ef09451eb60fa81f1125a0d6c3d6890a925b07d40f889630f5b49f43c88809209e554c3d6492591c623841ad88d891ab07c471e8ea904461fa47b948378f5e0d5c494887903e602dc41b825b0bb6182c48d88d5130e26b44b689e911e218441ae947891ab235447388e311c223dc30881d306ba45b246ac1f503a22494496831505760ba446a492d925a25f4699835d0c2226d2496c96312be1844699492583e238f4754822322a2247e26b819692370d5c494887903e223cc4d889e3131625c44f680c106ba38f47548221043e154a489d427112e4b1a47dc9bd121a13744dc48df839e50b21abc1f522721cac0f981f112521cbc13d81b906ae237c3af8747050221e44e189a512ca27344a688fb1391)) (q (ReplayFast.packedGroup 6 0x176c0c3895f1316184c3a5818309c642c4926418381b210641fa89850416261c27481cd0efa060c8cd83ff00664c8c417420b816207c40f1845709e2512422183e30a5d061e47785db0832270c8bd880510fa200c3fa81cb0e9e0d5c0f38613284a16bc2d585b312e6082c271839d0da649848e386fd0cb217143bb83fe82ff25bc012815102e24dbc0a780af06ae07c44c881cb050e23bc4f685db0c2650942d4817e82a32734057814f004a25bc0a8936f063a1c0414388ef0bb6061c4af836111d1061e1ae896b12da136c1fb4151815e053c058810707ea00944b7828711de176c0a8831d0e02061c4af896b12da1b440e986cf2385061e18e828711de176c14b85a905ca135c19f874f2822061a19fc35713162614309863a85cb53ac22183e519790a5e0f8817f80ee51220a8c96f050e23bc2ed8357120a24743818613122e074c8b6414f815e25bc1ab825d051221dc48689cd12de25f44b78397004a0d5c12e8289015e21dc0f9860304b602549b78419020e45ec9c5880b0f26053c47080bf01b626042e2807f07fe3fcc122414fa2f6200c3fa880b0f261eac9c5896f072e0e741ab81e70416054c1d09261238e13a40bf807f07fe23c4079882b017e036c03580690ee102be01280af12de0d5c12e833f05120a5c0a78991130a238c26f815126de24149f6918b0a16026c6bb415186ae097414481f32316261c3a682e4829f009419f835704ba25bc1448297015e041c1ca85332316053c4f482590c961d6c0a8453383ea0d9c1ae893512d6137c17483151196462c4b64395804a0cfc1ab825d12de0a2414b848d020d0a5e4b78357134225844bb853311ca1d3c46091a3101602543c9829700ce218a19fc025050e0e52057c107004a25bc2a6855b03e60cfc4c88977015e0a1c4c5860d0bbe096c0748798815f25bc4bb899106ae09740f98289091a4dbc9af89870e9a02bc172c2e504d2096a246c1f11d5238f411182211ee6345432583e51eea10747aa433f804a0cfc1cac96f06ae097414481f30a9a156c306825b015a4dbc3d2433f820e0094143833f072a0964325815123161d6c4f44395850e07cc1ca433f804a0a1c0f9833f072b096c9f6935f029d0cfe3a78025020e0a1c12c864b02a1080675483951a9505461ab81f103e650f42458831062a054403e82011c2e382471e825f066a0be44704201906207c40f98201044639f47548cf91b6908067b98ef719f237b20a8c1f111e5053e0f9828704b602549f6815113d20804366814e82a302541ab874f02a2053c36684e5234623920a7c48d2219041e083833f029d1ece0f881f304b6192c90b47018a9a156c0f980ad050e1c0219fc33f0e0715342ad81f3050e2434056870184b651cc3064457850e1fa219fc96f06ae09748c58288829f00940a7833f08ae27a41ae896c88af0cfc4b7936f06ae097422b84d70d9a0a24a7581630d9e0d744e646cf92ea136c4b546cd89ae25bc9b788770a66136427289e10cfb058ca8c453393420d744b04457867e07cc22b8287091a096c32588cb062a122a246c75b03a60d5c04a848d06ba483c470448d86ae483c47b4457867e25bc1ab825d051225bc9b7854d0ab607cc056825b0bb6183418e83f706ba0d644f0894506ba1b5c8cb885b101a21bc49d895c87ef074c1ab89710c2618fa19fc96f26de0d5c2a6855b03e626444af89870da61d34057826904b6176c17282870c1a262c309831d130a465c8288856863b058c27c94ea85cb0d5c12e81f111c60a2405f81d10c96149ca1e913a829f041c012896f029e2644482895f130e0b94057c35704ba135c26d84e5130a25dc0b18877015d0b964b789910e9a1b4c1ab825d03e207cc134825b0bb64a6c45f8801232e26140b182e51d5e3904a7582230512192c7be42e58bb625bc4c884f90fca0a1c8a088e284d30d5c04a80ad24aa238a0a7c107004a053c4ba892313d244348b4880309ae09a404a819684d31d6c288835706f207d40f881f304023c0c6af8d6b1ada07fc130833f12ba239c43942018eb60d5c05691a311ed053e08380250e9e061c402887d029e080404a890d016e02b40a884e5132505461ab815112d9080e0f892208403041c486874f030e201443e891f029d061e0fa81f1071245a418a894e829f1d3c083802506ae07cc0a787010bb6096c04a910d12da245c0568151980623c20a7c6d3221a25b2057c0af0511041e012896f06ae079c0b8936f139a0fdc18e81a502a605440a7895f119e25b48bd84e9100e202c40188050fce1eac844887d030e1c9436786cd04d2099c0ff8203040209144a387cd0f9224a449d87750f660c5449a81f70cfa041c17241878e9e07d40f989bb0dfe176c338825b012a12340c3431d92de00940b8936f139a0fdc22b880b117e45ec4c3831d0f4e219c8e5431d83e6257c4c386d30e9a49e44d2831c88af414c4b7802502e24dbc4e683f708ae472c4c344578f5607d40f9917b100a21f422b896d09d249e4954809504b6176c3818671091b0bbc49a8dc10ff6387222bc20b09d226f21fbc9cd12de00940b8936f07ee14cc3d288ef0bb61234271845712d6257c4b8934b0396555c4b1448d8a9a07c42aa8eaf1c82088c2dd8f7c88af25f427181530da6176c1ab874f039645ec4058803100a20243fa887d111249848e386fd091a) (ReplayFast.packedGroup 6 0xd5c12e8288815f00940fa81f3220e2592010c1f503e6009488380c3015e00844b68225122d008608380af0042030c0fa81f3004a441c4b8891d06be097a083c0af050607cc1ab8613020e096c04a814f2692236497a81518b6623d20a7c0af050607cc12d93ed004a135c14b9400820f1d5c1ab8613033602bc1c180c3004a176c305863f020e076c484817d23a1041e0cd80af05060d5c30985db0c7e135c12c875709ce13644d388d8815f25f401081070186053c0fa81f3004a441c1ab83790f5a14440cd875b015e096c2ed860b02a2240c48e833b0c2647d434f892082a30d5c1ad897102fe2582057c1f503e6009488380c30f5a0084083835702a20d6c4b8861303062494057956d12e5060e0fa81f3004a441c058896109ce0c6c465415183ea07cc01291070186041c0a78903066a0d5c0fa81f103fe3a42010c1070186053c0fa81f3004a441c1ab82850c020a1c12d8925012a4fb401087ad02a2240c19a81ff063621bc40388030fda422417b87271169054620c835706b607fc18d886f100e202c40187ed0f26200484486a524fa22d44b4896311721c94a69818304c1008614381f3004a180412d93ed08320a1431981070186053c0fa91070dde0d5c01081f1130e24144af833506be07fc74b8e010bce22044438ff90f7e1e7c74681a3087a3a3c74984dd07fd041e06181f503e600948838107030a05441428949120a257c1af8937065624a44a44185820e030c0fa81f3004a441c4b68917130e0d7c4ab4151820e030c0fa81f3004a441c0a8818512e2262c1af82eb1281061608381510186053c0fa81f3004a441c1ab8613030a257c19a818704ca4bd42d48830830b030c0fa81f3004a441c4ca89471ff6082a0a8c9b31209041e0f98025018607d48838107120623fc1ac893b11f9041e0f98025018607d4883835b06ca251c49d8934818707d40f98025220e06140618107128e23fc14889490eb605443ae860104b60254a1884d709ba1c6436f895282a32524012883302a2252a148c1f503e60094883894711fe054c0cd835705060a1446e89590eae472429394f91af6135c4a9894b0dbe5002130c40112d5097e7fd894083b725dc14188e4820f07c40838ea88337074c0e881cd120a0a0c46c40c3830a25540a7835703ea07cc012910712da08ec48b819b03b608f446b86ef03ce07c412c81ff1d16380c759829305220a342b8893d018633c407493ed11e23fec20c8987206a0c6c30d908a818715c41ab81ff03ce08bc017901f0f6a1ee43b587b11106030c025861b0d46178c83087d90b25076e1ab81f103fe357a0cdc02506ae07cc04a825b0bb6182c300899913c6026c30988f10506467c4c34185937a26540fa81f3004a441c0c2814d03b6066c305825b012a02c48b4880b0f26097c48188d902b649f448a88c31215097e0a681f503e60094883815302aa23844b5927d1186258a0cdc1f503e60094883819b12c2054c484419b83ea07cc012910703b61d6c0d2819b01b24fb48d0910d04b6026c216860105c9076e4af81531209066e0cd814f06ae07d40f8825f02a60cf448288d91c3a3a2c1438261123a087c11181da84bf07d40f98025220e240c419895e830b07c41ab814f030a097c754431d91061dc2172c1d3063a0d5a132c90509ce25da0c2c995004a0d5c12e81f304ca0a243ae860104b602541728337039a06143d3880522d225f219bc1f503e24844482891121e212a449042e5804a135c38c82978dbe23ea132c511132a07d40f89211004a0d5c1bc828704ca176c305829703a645a4403880b114e06ac08a830b06260c543968735221a135c38b867105ca139c18ec91d0c2645b2172c99718d2267a14bc357120a262c4bb81cd02fd0996143854d03e215540f987828307137444c414f829e0a140c1422586be3fec49e420b91fe0d7c49941838a9a07c42aa81f31c2e39f411185bb1ded053e1ab825d03e207cc0a7820b120a261c0e681830512061c4c589770c26139c97a863f0b52176c70c825b01d234020c1c98f050e07cc012860104b64fb420c835711c602fc319851111a21bbc1bc81f503ce07c43a98183129207fc34f8e771ce63a146ff8263066e0a4c2f385710faa1ca444086170c361ec20c1c90503ea07c4881832b126e0d7c0c1420b829e07d40f98025220e082c1ad891703a61d6c11282870c02249412d809506ae02fc0f881f301c2385c73e8791043e20241c74225829e082c1ad835911fa0d5c12e81f103e60a2448e82250bb6096c0748e7d1a02088470b422586ae184c48b81d31a660c6c49d88fe841707cc70a81f11cee15342aa8183044616ec773418782a200920c1c1f3004a1bbc31982870c02096c77493ed0832179c442881903e638540f88e771302088c67f8ee707ca4a7c771417f8c2653d20a7c1f503e60094883896d03ea07cc01291071206053c4af835704ba0a240fa81f3004a441c1ab88e1017e240c0e6860104b602540c1826303fe251c0bf880b0f26036c4c08221044a0d94709832b1269060e844880302ff42144b9414f83ea07cc012910712be0d5c1438971029e25840a8c60b11dd053e30981cd09ce42ac97a88cb10ca089c132410783fe0d5a057c8091112202c3c9835703e650a44d291cc804b053c0578107004a25bc0a8817126de05fc143835711de))) (q (q (ReplayFast.packedGroup 6 0xca434193cb061e1cac4da45ef8bde17ec12f4641811a04e4a19463fa7224912245d185056904ae245812b093d18ee82391ae8c531b7c5d9461b8eae190230bc1c909d629822f0c4e72ab9171613281428b5f1d2c33c83230dfa46f496345ab82da1bac9e1459d82da1bac947848106a5164e0ea90ed031d1586a1092468abb034c014455b8656487a29ac16309f65462299c3f7049e2abc12f45018166029c13044c3a732436a246c1d12279122e24e92450d4e0ac2000c0010012043a23dc28125dd115e2b8881b102a1efc441879f05c60adc3778c1e888715542cd859900ca00a2052c0a501d90fee2ce947c802f005ca8843f7802e4ff21d0c01723510e5e00b9144872b005ca604385802e52f20b5c01702d50d0e00b834286c3005c8fc4345802e519219fc0172359052600b8148867b005c884433b802e511a19cc01728350cde00b93f8863b005c8ff4317802e4d3217ac01725190bae00b927085cb005c3144297802e46aa148c01722350a3e00b9104851b005c8174269802e4232133c01720f504b600b812c84cb005c7f34261802e3fa2014c0170051097e00b8560847b07848be423ba0ce44e2112c0392559082e1118fcc840716cca3d41e789d24b820edc21d1882089c61841d78376555207bc1cd01ed069e19386c483471d3c9d841a1870629b20cfc7430e81067620f83fa8337074c82a4117822e0a3a0c3c75b2805061636f93ac83070cb4a78417f810e068a0adc1290a69054621881a68237059c23d40d1802e09741ab80d081bb074406e40f78e9a489a065d43f297d030e1ac8a7e815f034c9f5406b8eaa4e02013ce7d04423402012c56f0bc1008607b84d7015e0094065875d00421804834806b22ae276436b815b050e23c41428987039e0d5c05f80c3030a07cc12d8095004e03843c58851091a130a07bc01700d6032c0128021018606142af85550a9a156c3ae860120d2520c013848d023501ae01280cb0eba0084300906903e6096c04a8285050e009c0a8806b09b2032c1428027221a25f2035c0af004e030c01280cb0eba00843009069050e0a140f9825b012a054436b815b0a2218cc377835706f2079c472897711a602fc0e891691016200c3c981ab0fea036c826834500d601a410180f704760c742f3415186ae2614476875b2345046e0138f6b0a9a005440e8f688197009c46a40c3804215740124027804e046c01080c3015a00940f9825b0c16176c14380d903ea441c1ab896103b626741ac86131a66214c49c4027804200948ab80c302a2462408d80ad03e6096c2ed82870506075c0fa9107004e060c84b8b5301960f7c3078aad09160c540bf897113160d644a0417f9a66261c0bf898483070d5c4d889ad1356184c0bfc4d90c7d009e0fa81f3004a441c1ab861d018a05fc0c18987004e27620c1c02106ae07d40f887570c7e47ec26b84d91e0626144a98d33062a0c2a0bfc35712e2278caa489dc8197032c7ff4151802e00940f98021015a096c305855f0a9a156c2aa8eff290613eca75411b86ae030c14182870236262c3098187033e008405681f304b6176c0fa81f102a21d5c8fd8949242204941898983131e1a642548d3882a3030c141817f130d046e1ab81d30236184c0a8411b8042030c0568287004a046c4f14151870a067c01080c3015a00940f9825b0bb607d4883835723f6455c0cf83572852222c8448267070a074c0d0837903ea07c44b6895506760494189869923e9046e28081968187054408d80af004a030c3ae802106ae07cc0c1819b129207fc300887704b641a44bb89850a26056c0ce8983044a082c4c34225812a0d5c05f81d109b20384134878b0e46422445a420b8966481a0cec35703fe061c05f8021004a0de408e86a50fe206ac0e89157130d066e0cd80c3004a157c0fa854d03e20cac09283130e6a1a4c87c419b8236060c0c38357015e07d40f8819b03fe440c4a4419b83ea07c40f98e75066a3a220c3c1f503e20c548818949062e20da0c1c0af03ea07c41ac8183062a440c18a81f505d2246a0c1c15106ae02fc0c1904f10161e4c8e68553012a019c3d980c2830705441ab8025018607cc0c1818703fe180412d8095239a073c3c587912112202445a8723071d061e010802522ae25520c1c0af06b2060a0c2c17f1331060e0bf893b1279054608d80af06ae238c1ac88db02a207fc49d88dc82a307d40f88151066a3a420a8c1f103e639f208dc2850187030c08d835703ea07cc012910711c225c44ca89470fa225ca08dc0250042030c3b094690186060c08d8151132a25620a8c35703ea07c414681ff1c020b646d7411b8186060c1ab81f503e2155408d899511ba0a340ff8e0105b63a6483681511d29046e1ab86130042097401280c303b21d848a181831b2e0de408d81850ea226544a9894b0b66144c36b877b1ffa255434e9207096625420c2c021004a1d840ec9143023626544ad411b802e0d5c05f855f0aaa15342ad9483004a0084a9b8315051a0614146835706f207d40f381f103e607fc8308c431ce6380474787d30fae08f411d833903f207dc1ce87ed03560bdc08d81170d461a84866418586ae02fc01280212a6e0c540ce81ff20c2505c17a418386ae236c4a080c3132a268a0bfc02122ae00920a7cffb05110086012921d0041041e3af91d48187) (ReplayFast.packedGroup 6 0x279e2b4922b0b6925f614f897c93cb2e74367ca950d9d278e1f68191279d278642d868c93bf21bca4c825e93bb00ec69e497192e22e124edce9d1c56088c79c49d7844e08b470249d59f12353a4e8cba316d62a045d095811739241e2848906939f0df40e24129854204a24dacfdf136927363ae86510e6e33724e5c7330e861942030c061024e0f4a4e4c72d1911270e2199074937f15142a8868c937b023c0b58416937709940a240498096012475249b9960a4c7c57b49b79a5608ac72f49b5962e0c9c57049b38b2e1ac24d8c85b10660bba4d7cb9d11962daa4a5cac123be2dda411c94b05ab208c16a8df0935b06fc0d888e907ce05122f5c5eb028526ae4b58312934f176412f4141836607040a04479a6d211e494449a5908e41b24aac59b00be2552363c7510d8d268e84885d893431664a4c499f8e7e070425149998e6a26624cec4e914ed26662ec896a932f03ec48949958b8e1bb24c8c5a704bd263e33390d89317216c34985450d61261e02f8214930b2604358498392d61d124c0c4b529c925f619591a492f31e0c10d412ba08e04aa4bbcb7f16d613645c04975820a00a2355c5c90dca097a1c6c51d0d56097a0d2c1a5071925ce2a4847c92e32a6c5e9938517b525be40c90d892db2f4c5ed84e9153525ae35686a904bd25a613281c492cf0e54269c16b09a5174e2e9874492cb233c0824963a7ea28224b0c96112c63e0c35d8f7892c71ae435e8f7a92c33cd479886b71e59257e8018d9092bb00843ae83450e29256e2d189ae92b31a4c4a0869092af0b44283495584360d8409681c492a706e44a24213842600a24a8c18d031607124a7c0ef0215252e4118da492930a9401449479fc20fb248dc91b1eed25160d8819292831c2c42d493d827204cc433493b827204cc0e2493985fa4b7a49bc1350276071249ac3610389039e07580e7038924ce1ca891092530df41528867005124961329026923f247c3de492382d61342490c3950999247e019949a90470b4c16b8e6084c3098424f44ab904612aa477c69f11dd23ee47d8e58923b0d1c12d491b85be374248ac2df1ef5244e41982b09223174c20b490d8b823fc2485ce5f1cb61be471e4909a8b20e3a482c17d0535240e1ca84d2869b0d3412948ff8b7e0e742b68657206e40c247ec6df02dd11c624480f50cae11c438148fb9b8a0b7c1638f2291ef396c0bc8d4e91eb37a472c82c71e3105a60b48165005123c60478414825304a408248ef83fe0c7c80548ed85ea03b2474c1b12369239e1bf812503891b9e8c293f688cf102c37394c508cd239619590dc861f0a7c18745cd9b6e173422244f38ebe13cc29844fd8ebe13f429848e385ca2386068827a80bf017c02d81c491bb06e48478eff0c4e119246dc1030cde2ff246cc577187d235e8819397090123562b9913085970b2c9bb48d38332128a468c1d9224d0fee16f91b8832306441fd464183221902467c191292d23060c8950a8d5f064435745c78322171a45fc19118a922ee0c88e2691730644a8a48998322306a445c19128fd18b60c8862c8633064418c4877832250ba437c1912925219e0c893d08ccf0644333485b83225242429c1911fb9211e0c89366906f064485e483383224782418c19124c920660c8926a8ff706448f147f18322434a3f4c19111750a360c8828c8f07064486f474583221d120e2c19103891bf60b184fb2411146e55286fc8a33436c34641b597e20eb20c8c1910f0646e461e41918a3206446538c81008221fc640851b0322329c98d81b48a373204870851907c6327c651851907b2324428c8191194e0f949688c0d185200cc5f487830e062ffc4134519987a1fa461487f117ee14643fd8c808a3320646068cb5083200bc3c191350f7a42fc3c3851902e24dea28cc7830832064465385190a3620c498685090dde45d42df8c96906310640c88ca70a32146c9858783226a1ee4441857105c645d462585bf262631ea40cc191223a329a3fdc1912672329a3f8cc3d0322329c98d8c810fd315dc61487831a1e327c870930319721dec62d47e7962612a458747e587d616642dd47d984d6096a3eac5490b751ece14090d48ef715cc3bd4739864e2aaa398c00b068106f62cc83ea836b06d40de818f0322329c39c87310a32146c42347ada31e1e9614091008f33154434946c3a34e1b0a3c1cc3d18e60b64614477d80ae32ea3bdc2cb22410af607982bd021d1dde244870325ce4ac23b8c64b21891d0601d912c8e5303d4391c03b022242ec1d647038912410a380c6850a82429a366d1e720351b1654b820d952612a454d41918322083426b87390e624a1a106c20d262e083428c851b0d8a470454b46c58a32146c994451f89522f6a106c19109ae06d40de820c8323135c39c87310a36147c36687190e2e49b436290e10e0206d40de92cf03211b3636685190a361bae3758b9c8e03325c64f8c5719011bf636b8a8909b62a12375cba309b62e6a36bc4dd09d22eaa362c6cd0a361b14367d43515011b363668c970836320436786cd192e108c9678c0c8d9b49fc36646cf8d9a32d42108c968d9b146c28f909126121b34645842d180d1b36213842918291b1628c8a970a32146c7a98b9c8d470c44189832b05651a8627288ca8d070c9c2d9891283b731ac0ed45fb843a31dc1118c32861f)) (q (ReplayFast.packedGroup 6 0x32421ffc4bb07fd38c6423825e9c5715f48804e278c5e035413d4e23a3ae097a70fc74503221ac20b7c01902de017a70ed2eb095d06f60de90c48cbb19741f84e19837209ea343c0fb05691a06343853b0d010cfe19f91169c273d14685822f1c590c76309831c9c1f3a8471a458981de1772097c589042a4e4410b812f2931383607d82b29c17461482f4d799af23b524eacd0913a9381e658850e9c0b41cc61982d905863882701cedb1b65365e18b845e9963447c0cb4c41952e2e041ad8b5c971f50b41c78b8917c52d566cb8b5506c62e3a5fdc1eb18822bea5b7cc7d041210ac65844c988961114264891094c72dbc5318bfb170d37fe24593f69bfb15fc30086470c9a27826eccf07058e3742105c20b1d99375e16d940c9237246c71e40c3818606845a74b6fa5a6298a5accb6f16b20d745d84d678ca242749e94d09a3723b5262acc551ace34224c8c2e504f6092c4b589908b4f0fdc17285a69b93180419b86509ad74aac6b54dc79f224aac72d4dc59f8e3b241118e5a92e325c42d9950e9b833d4c54b4dbb9d9e088c7e74c339b6a37b41118da495ff3eec77a8fad01f23c6a57ece411aca2be61118f7c8a97152c57b8a4d06d22c22502cafd140a232c0608af895fb281417c8afd091a2bfa502ca05119628325bac2231d7929be57d8aef16322c4c52881a10da613a4619454b8a962dd41b58a6e8a970d942a54db7932e390a6cfc5b316c1365e5558a7c9b1b46e46c3cebf1ebd3616661901e85470a8ca0c4d79a372353c2148e5a9aef1c2c38289829ae718bc9f04d6b9f2e3e1c77688931bb5359e2148f5a9abf396c6f58fad1dea224c7e54d5da9be14226adcbc909b62f020d7c1b7035d352623191168c4f1184a5f8627268132e628782e11971350e0b584d49a730b643cf465d8cba4e424ccc73d13312d4601d912e81f703ec5a8475f8ebe1a42699d36b0aae3762697d3d50cca273e07f80fb139e0aba68ec5cf0829346e5158b9f16d62e44689c7590f5d343e72487f31a9d2d4e3b08b528ba718c442d45cf8b9e174a686cb13263e2bea684cd7d08463e1a683ce2d164234169558f3699ff118422f925f036206fc9f249df8a8a4c12321c64313bd2fe65fc8de8998700f466147258e4a470a4c1c37f130533e67b88d8d02ee37aa679c16b0a0d33c69c883e899cb1d44a774c19868e306415a45cd8a9e151c2ab85cc99bb1ab48c84cd1a556277601b89dc998700d401c8d4299834bbca6f93108fab15443ea4cbb89020ba2126c1f302064b14126802894c7298c54e835d14e506ce0d9818e99733e6c9558e62996b3e3c9558e58994f0c5c2324ca3974216cc5cf4c9f8392515264bc557241529ae2d98a6a932f265c16c82c11b8d265e78582c71bad1b9670f8da3058638da147c2fd10660a3a1ffc89d1fe60ffa0d7c1af031d1a8e09286a2868700841a146d78382265a063c4e70dad029606380a4874300841d0409f8bae027a153c6e5054d32460e6905688cf189c2334c618cca3182472c12511c9322e3b0957a944b00f493a45ef804217ba11dc4b104751b8e3368a2482371b8c08d4c89898a10bc2a38415003e152424145f98bf217b4640c02104bd1e0e0fe878298f7168c3a24c7782ca523a639c75122a904c609892448df70f8c37d431d89ce4bd2186c1f506390bae18682ea867f118c9c8428f8bfa008419f828f0b4d03de5848aed160a03dc5264c3d8a4230f454b4c6b81ae07124afc41912bd316ea868f4698af075487d8924836b00ec0da4b3da30a42524d3c021134d2cae59e8b2b063e2e125b6cb6d16e519060448640971b0cac80a409f8122027a590c82325310d9e5908b8d06ce0da452a42c585b60b147114c559f5a363420f8f909897312c5cd832516e5312e5cd8af694972e6c525832514f92e3657e836b14f12c865548b8d06ca2c82621c1eb18832e1c1b58a72987f408c2f14b5181fe0712153c2a706a12bc62548b9c8717496c1c54a5b94fa0c7c52d4a6794ce2bc457e835f16a12bc69a7836515e1299e53c934f14cd30f62758bd4869f0a941a74c3383961d3c8df4c2993c20bba575c7490cf21b02227c44f15d5307e2ab85d513661d124d3c28f134d306e0468252982b2b1c0ff8b308a43148493482e0917f206445f4c0da58a0bba28ec4e5170d0a462fc875d0522099c28e438d871a1d12603c36301ed300e7108e571caa385c07c8e3c97ff1d7438c4bfd9d5238f41108d148823023c2084bf780be41da5f8c5b904bd2fa671f92ab1ead26560b189949767216c9094baba7220fb25cdc321064e2c5a5a9c6df0e892bd639b871895c3382c67249958376075c0b08994955b337c9558d12952b2a545568e430456346a556c22d0462337a54acf311c5208bc684496792ce38a470182271c85259e4b3822d043e3ac2443ccd11b6208846d043898eaa0e223f1c7e3110d2a2695f901e950b07f410b8783843a1e0a53fcde91cb23f0c7df92db1f5529de1ce92768c7f18fc9084a6d87e201860308142926741dc00c893292cf3a6c1118f3087970f2c1e6896694c305ac2674a479c8234641178f7c944b0d2c07f82b492270d540b2891306a127be1bf812d0052071407f831291e305ac47847e1803e3122062c0c50fc127b61779127056927ae6868f4b045e38c2248c1ff092127a69379385179d) (q (ReplayFast.packedGroup 6 0x65418a891b11f524fe5c08365152d16be5c085af17a923ee57d80f1162521d65cf8b6b033628aa398c0c306ce07ac8c2899d170d065619781948cdb1cd439e838c832b09f414185db032a0cb42a945e18bc22c0a0cac19504fa0e4c141839101260964196866d0e620cb464b93ab056204840a14731865a0dec43a866d8cda4eaa36bca3f27ed154e5728b1315662c5450481ff0eae4bf20cac27d05060cb40ca8553162d1b0e58f8a0f14ae250c5918af3127e1b0a0cac25901260dec1c88283072609f4305832d10ea182439890d50faa1dc49df859722221b5c47d82c50a3e065417c896d06d619e43fc46d78dae050a398c25904ae024c1bd839105060e4c13e860b065a21d44ca873127220fba398c60b083251240cb8ce705f225b40be873114dd265647d87fd15c121d6253819727561ff417c8cbf10ea0dac4438bc905be088475a4195932a065251fd185209121d65ea8a3f15ba2f6c5ec85b31f150b1616288748ffb085c4c3875f8dc61e0a298d185249514be6768e6f04523842049c52f012604e409f875f0e221c2c298475f8a5e024c09f875f2ac615fc4df868d259641b432f90cf00ee08f43fe82892586118a3afc75f226529365078a5716462bcc0e48eb092932c24526836315d9225e44b863c8a5f04fc04994cb012614bcab18ae3062a01dc09f82570656019c1448c0d1a36097415b813900ea096403883430266277c87186771292298c6c68d34929300849b089490a1a1cac2984c0d9dca389a297cae3027201d412c8071068601dc0338315181a14bc6a04d4ba7ee4d848244d4195f62c0c5048b1514a2237c668c09b22d514be03b8c0d15c604e403a825900e20d0c09f813301260c549d5833105fa532c2974c8b9b560b74737452f84ae0a2433b8e2704ba019c12c87ef0a5e14349b08d1b018634d46c38c8b05be3772645cd41083e373a606c13f2136024a5b6cb6d0c630abc31888ce96db0d5448981b90c6239da571c13900ea096403883430126008412b860b2272480c3958ae31292298c7734ae38126480c305813900ea0964038834312362bec0f58ee694df356435b8d56939f3d8c1118ea48e630b6c75c81f703f236641d5881b0f1235649958e8704463bf2391ccd1075a206c3d087231a7a35449838d548e470eb440d8789139e05dc3988722939f36749958da892b325644e74a5d95622b8c50387d1160d273e4cb8a5d139d25664cb82d912b1297616382231d15273e6d882231b4125661608919844636ba162c2c51cd60b0479248c18e6a1cf439f838c8423273c158409381260cac10846ab8b662c52108c09306fe008412c8a5d026601d409c813f00ee01c4144834304221aac17e827304e2239c0b58507118224642bf895892334eac58148c198aa230448c46ab827201d412c8071068601dc144813f0266019c12b83151c4e19dc355891b0afe1a4c9b286a906251aae12c8d1b18aa362c28787e70c0e17d409842118042176c18a84190c1618242fb86910ed22db417e827304224eac4c186ab14dd2db60988b6d0fce32d25b6c6911235297619680928e3b389c7f0871c934346e46a984291cc51b9e37392c48bc32acc5288b151626178450447179ea63592336c717191619b4157489f959628ac59b8ba10fa22e7a2a9cab3162a2b943e88a0885f32a6c54c8a5d148a1f444fb409380ce095c18a889f066204cc03a8139027e01dc03882b71dca0a247138c0d196a352c2bc8771277e268413d8a350176024c5b682f90efe154c3ac8be28127095c12c860b137e024a6a5c289181a352c1f44c0d84b20d0c0108257083219dc62a85070a1e4d840b582d10e22303233bc5cb1fc6230433b4d4b84ae0a247138d1b0c161da41c0825704b2182c30480932596278439e90cf1ae5024e1a1802105de3b9c531936112920a9448386e301a22304049489f827e227c3b887d5065e484c888891b0fce39648dc8f8e913f04fc1f4805904fa4a9c1c8825900ea0d0c44f891b0afe4d947024bc99c8236840bc8d4a8a3f2f2428f8bd4913f3b5461990732372382444f8d4e9233106448c850718a9246e48d8dd71cc20b746d24ee79eaa38f448d91b89dcb452c7f083e8853f0a7c4be873506a13b8e0fe821d031a062c02f8edb831a062c35748fd842e1e0c37081fd043a085c10a89870f06006400d88fc985f08ac1188e6885730ae41668c2e9d7f16fc5f34e7f872a135252fc02d202d296e52d83270636297a711d18d26b6097a437c12710dd1fee3fd8e7f1c45164e75f85929daf099c38a4ed392d64052762d3870bcd3afe05980a704ca4372759c8e904f5388e3fd8e229d63026ca094ea394e62dfc2718b8698a730c41608c528def3d3c7a886f71e993a767aa8f65083a3dd274dc5c117cd3a662e08c749b9300843ae8dc8929343944a483509d2f43941a882a506aa00a40db8e9583720192749c86701713a3e010826721f13a365408b6b06b62d5a5f3c57117ce407a744c66708f93a1642d94d69d0339f405c4e7f849e097a73ec08704a2176261fc56f187e0ec273dcca7082539e61928b8498b71bd480b4b5598b63cda555caab16a905be00d816e9cef03ec1584e75824e0e34321873d29aa4f8a739c98b0e89391e0ef876520dd05260ef81489c77049c9229499043538d61e680648fcf1f9c58b4c91a34e) (ReplayFast.packedGroup 6 0x6a2482cd3b04423b722a5c22f044633f20d0c2c31b49030e06181a0889f338c8dc8d1e85373dcc68a822f1c7906860d0844f05350d9e6739449120a0d9c2a5493f83fe27fa1b3c367230a2a92482cce7289224144754907a40227b22aec0cf0ab903de4a480f691df34b41108ece91a344045d5401d8e5e00723f0c9a11f3506f659e9048812703ec44540238e5a008a00bc093002e06f222cc273242d043e0bb8daa802f005c2bf8459260217dc04989bf218a1a343f080210cc2043a3f0c393096e1da222cc0170e161c1404982591926269422c45d3851209cc44b4459802e1c2c38287110bea182c2bf93650126008412c83ed04321f8431683f70d12197c44b837b04fa174c4a0845918aa2316196889e912f32bc198462d8b4206443168c868fc30084382857f0e1617d410c82590506508c843819107ee1a2432f88c48ba70dec13e85d28e6333dc93646cf88fa43643f093a08b5f1e0c1fb44a19fc2485a202c8c10941084e5878ab3162a084c57241138226143a024c91b0aa5005e3678017009209f4198406180c20faa024c5af096e012208dce251c0208a466d40498d9e005c12c85db06620e44141804924022344156889680931b3c00b833107260a0c1c8837b0092024c12b82590bb61cc470385090c1217dc21a918502361f54157889682374614022802107da241c0c888ef04be0f2408d816b0809241e39b88cf112d23be5b68897a756154a398c0170d9e0cc41c9837b00921c2429880490c16141c384825901261b3c00b8045096a0cc41c9828307220dec010825707da06441fb8731079205ac44c845b299e117408d898e8e631c245b693ab0bc11ca609281e102851c8e9c892168d9f1b3c2d7471d85b20b6c6f046cf802e012426b8315065a12dc48d82ec802f0cbc00b46779c923adc1108d1e84271d4447741139826014200bc0170b5d01b651189f706b6287200bc04904ae005c0368113083210d427c81710512097415b82ef1ad64fdc6d28e490e52395a089c04900da044c25b8c1304b20142089c0170092024c01086070bea1c3c3848289070214c4087c3ed0432485a036c25700920adc036860b096e14248c28a63042501b60248c99002e0a241c084a7056e0124049825704b20c54384870f065604f409b84b7022614c41f68fe10cee275200bc09304b24df4024806d0c1612dc00b82ee80db095c12c85db062a129c26b84b722f2141c8c2806d263e043c9ce8b84880b1014014458f86ba163a2d7c093037b06f41f942199fc208644c14531908e43121c4c1c50696383218eca511606138458842f5a5561c8a109ce3d23723d52024c049230612dc024420da7ce084a0dac22f1a29065638e8288809309640cb8257063a225c36b828b036a01240ca80930bb60c5444382f50e620e2443a820d0a623a8c6ad904f100e1fb491e8b4109b62d22106c2fd041a345a1c4c7310b5d0bd612b831d112e1b5c0da819504b2176c18a860b05ea1b3c8c286df2496402488c84cd05fe0bf40d68677189245e414442f5952e0e2417a8b9c912f09640cb889691f72c4426c8b0291c751dc5c3835916c5225e18e81b52756221a2d7cbd117aa2a5c2718bcb230a2d7436985af17a5221e5898a5109ce13a4581860b16311a0e13d8288863b06d402481950126008412b82590bb60c5415b832b032e0bbc37393c72196221c170896d0c1217dc34187fd041a0c72443c2570bb6182c86890090d9e0e22106c51f09d20832341c2e117022f4438b8a970d0649bc308861317962ee456b84010e391e0644b942c87132e045e88bd318820e242d98896863b0b8420c8be914c646144a18ea2858b1b3c6e089e4836b01240ca809304ae096418a81b505da0b1418e875f9c823dfc16f8dd4863b065c62142c5862a0bb416286d710ea4cdc0cb9225063a4cdc3af820d06ca1e0243ad01306610c765c0893f06b247cc5ae42ed95f6232c58941b580920654049825704b20c5415b832b032e06d417786e7278e432c1768a630e2e0d5418e8735219e147c10683690f010bb612c81970042095c30385f521a240245b08c4117120c7425487fd17822a4c5be8b5b05da53e23fec127094219b6396866c8f032e142548b7c8ebf34c473182211da11c5e5c08a9706d22f5218ecd95263e37d40bb8a72836b39048dc8f588093129c0ca809304ae096418a88fb0092182c09e832b032e0bbc37381b504fe0c7497c8cbd130d0c763af87170d9e339c98f85a915822e0c539831d16d51c5e5ce8b43152e2b5c0ff87168ebf32f480442f5a30a3d4a0dac25711f60c540ca84a70092182c1958259026e04f40498289022606d484f8946836b19dc62a411390ea2e72087c0f1170501b65c08c4117a2044c5dc404991f60adc253819504b20c540cb82ef002e1fbc4b8401784b2024c7ed8045027a1da415b802104ae1064304801722024efc1ed81b501b2426405280ed120e0bd48c280ef14c6221c556810f00921e0403641b5808a0adc144827b01a203bc1528a63110e06d47aa4017865604f412b875f0512005c371d2f90ff9005e19580212892298c1be82a7054a005c17a88990dc6064474b475f8c120cac01082570702238c1398271136222643af801691c70084a248a63054e0a94471497192e20b847ce91b91cd10b8661e82e0928727a48f448fb894e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f432186ed964218fc58b464387c633640c18216839b00740e081cd233903de3218c9713be005c0498257003a09f41bd81c103be41bc396872b0fbe03dc0a3814500ce06fc70686ec8fbf077c1bd957f06aa06e48768e772322405207bc4a70c86024c00e827d0382176c48d8b17147e27c407b8887149a16cc8a846eda7561bb2321c017233a0072049c1c105e2073464b801d0652005c2c082ef04ae024c502463fa81218aca05401d8382007459081c1003a0bc431f87ef04b2221c287864313d6292c6178cbe8c7f070400e8b2104ae1f7c30381c1003a0bc42ed8b17110e18fc321c0670c8518fe25390ed0c7e434454a8a67273a29ea3efc1c1003a2c8400e814700ce0bc4376c8870c8729445898b15141254a4581463fa202510a315c6bb0d7a3f3a2e4c7e507e5169e71491b91e51142e0e893ae857f434415a41c1896e426c90e87ef096e078464b8151057e01d40e0815105e10afe25b8146838300840a281bf038204941328e77057e1f7c0618961162d133e092896b130609cc18842ad81f60ab20e6c151065a0732098c131248a24e431f4219843237e49db8da6839b05443b0801703be09f447e81cd027e0f8490b41cd82a2133c13e825903be1d842fa837b0042005c2c0891b039a049c94983d90c85073647e81cd07ca1f9c69241cd8bb62c5c51f8a5d0a16019c76384a914a62b9c58d8ab5141607347ea450b95c2250c47544cf865e054222ccba914050836a0f87f7143e0d6c4fd4151803a005c0a8843b0479054600e80170b02054440e804122ca2d220cacf611ece3c143bb8ea682a3007425b8017041a054400e8257065607848c181950876277c3f7910b14d90e9e4e78e38841b007425b94cb0039024e0a8843b28a6142c64b85c916ce122a00ec01d04b21ff40cb809317f60e9c00b820d01264cdc1f18bfc874f083404984a704b21ff40cb8315054f4eac4438d0c841b024c00b83a7076e17dc3fe801d0ed2054412b82590042160419c820d0dae1014153434b878e18ac22f42a7832e2bdc48d87e6841b09640cb93ab162e221c10687e7222243142d3420d84b2065c57b409384b2005c1d383b70bee00743b482570b0208341f183e10512324c22c828905de00844d8825f01260a9447080d10f060d2c44c40938512024c1389216841b09643fe8197002e00743b482570042160410687370e8614c414482e5054e25b2106c2ef04b21ff40cb8017074e0edc2fb801d0ed2054412b80210b020cac14483811362097c26782a511c2034410644cf85120e043738769056a03fc26786ed0a6225b65318f7116ba25b21d3c7fd003a1da412b8259002e160418a94050c1a325c0cb8b431226030c38793ab12f2129c4f283a71ee229542728a588e1f1c3c157497984b21ff40cb8b43003a095c3b480170b025014306891313be43144bc4b43803a1da400b85810c1a0bbc38782590ffa065c64b8257140b28148c282a515e7120c1628deb1f963eec4548e5a940b4ba415a49138b920df4800870f122525e60618915923624523fec01d0ffa005a48acb5d162d1ff621d825902251c3e1bf83010b8d007600e82888c5b396c76482211a4d0a8e72c8fc517f23ee210ccdd3122a38fa00ec25d0c16095c12c80170b0208640cb82a3003a0f5492f881d0022246c6248b42803b0a8c12c821904ae065c00e825d0bea182c00b862d1fc62bcc6af462d86620bcc71582fd220e4eac58b8b5d006a29ec2d995091bd90a8e12c82190042095c0cb825d0bea182c00b858105de18b41f083d524be0a8c40e84b50022004c2408c49222a357c26682c48c5b007412e832b0c5a3f8c13d8d5f03724574162462d9c563f84a5a4219870217d412c8021002e160426b870f0e1214c410c833112d6260c2e982e504e618bc155862d07c6485a316c91b162e2e2418a8b5d242e019c020813900e228141a18a6684331c3c1c087090a62005c010858104320f8c1ea887f0546003c1e9c979242d086600b82ef0bea182c12b825900421c3c1c087090a621604885887f296a003c10c862d1c4e4eec3fe83d296c7221c7b84b5d9ede3dcc35b8f7691e306e447884608b4f3f2c35b8fc6854717d44b58cef0546169a5adce1b005100d601a80330072353a01acda5006a3512576caed074d2d260f084b702852d0e4438d5e84ef09dc10a4b41845e3f3a59ecd231cae08bc7de4a579d4a1224755417d82fa311a4cac9950661293652b8b2309d629324dec1b908ca26f258fc55d08c92c266e682df1ebd19a60b58e7e8b4316843344af79f7e2bce48d8886957f00846468396941b0d6c55f4385870a490a501cbb109c22f824f8ca0d142227c46038a028c7718ec1574af1a5de33fa576c17b02fa3512571c70513492ade382870b13491f863f387e11605251623288dd12892ab65d38bac954b376416c82c11b85250e254894294df37446de8dc31bca03e46f34a3f962e2adc52a8b1f160a33945064a0fa7be0a5a4ffcd4907d927b6018803b199927a618682a50661024e195813d0ed2024c61449e5960e281c57b819b160927565d08af11731268605380b30051267605380b3133916be382870b0d1216ba4cec1d50b8926564b58896931f017c1818c6a92e306e40d8818e9293143c17087e11971250e529809b14150e2617f83010712075c0e241a98d3e) (ReplayFast.packedGroup 6 0x17a4811901a8de332ac69146cf826e039a333c21f1d75197e4cb95031b6d104626584108c9b06ec0dc80fb18c1191e01082968c13180c736856d1cdd180e2b585670aca39c22fecbaf18e62e522fdcb2f03fe2b122facfcf1f7a39744548dec8be31ccc39d87148bb7071407d87f683432a9471081a11c79174e31a86f0820b06fc082855c8b2b135474a8d428b030d14a33412d804204b44c783128aa7193c2e7451d927e285a28dca1903fe2802268cf950bba37ba227c4d12096113a268d1b91caa107467d412ba48a04aa21dc971215910d6077811085db171c1764431878a365a202cb810a3a2daa1fbcbd509be2f2a1e4ca7d14f212a453a43a18102035a1b3c6671c3d0bd6007801b079106960d28d7a854f00a4147c0710b8908c651784a9145907c61ea846083330d844ba417d937e4b2c73f40c7818e146c5438aa909be2a8a0a8c1cf2516036a089c2170b3e21b463d40f9a1960142024cb131606139458c401d84ae096407c801d0c16180c3048017087610c402489bf0ee21e6c11e8691032e4b2c01089bf1242044c19590e3032e1c245f78dc482270a24649868d21921da44f0827314c65122024c01d01f2180c00b843b02a209f4459832f065a012200ec0f902fa044c1428393002e00742c0827d06f60964010881d2602003c02087110e0a2b8c0cb934503321a2411883f683334c0438886930aa2198c83b8ce7058a432c804401d82260a1400e41319d5e2be4720411382fa03e412c8113026218043258dfd03760df40288a630bf504c62bf8257002e0a24980881d0e0a1c2c0209195026207c40c8c3a104f504c6144838126ca06642e98744822705f407c825904ae00840a8864d0bfa0a0430085f10c8e192ca5a9391231604c41988191103a0f6486593c705de004c02889b10226122c5794191856e0fcc177813900ea01c409986e706861014287894905c21b147258d7905ea2bf2098c021296a0cac098896b063206441ec9216832301445fd850f05c21d7c3f0417d81f205f4142801707c616041f0827d103a003c196944082fb03e412c813f096e05f42bf8191050218043258dfd022626fc965837f03761cec0cb821709a20b14673419181f205f42bf9365096e12d412c8257002e0a2498083d5103a1c442fa8705032e497c00880130826317426682c5086a2a9472d417d896e03e409f84a704b2095c0a8864d0bfa0a0430086470c96044c0cb817d07aa20740078191042a339ca2485210e2d06460cb81510be217f418a802106fe0cac4b5828f054d05f60cb83ed272205f419882b71af227420bec19706560d9a07cc19102fa1824305934301f10afe0d881bf0289064617880f882fb03e42a9817d057e03e4010801d26021c148ce870b0d120a241fb8381108e06441f442bf8b02207403a814682fb03e412b80210aa600740be857f26020f8c40e85f503e21a2417490ed00263b4c15f45538bfa1804267d34305e105f625a80f904b2095c010801d0afe4c0438885f50e0a467438581f10d12065c14484cf1c4e0b943678fe3099a3154594817c8673089c72e4231832252d20e6ce13039a34a41168ce2839b08c41158e5c81f3073407c86030c161a440ef8259067242e413e85db164205140928552839b03e4301825904ae0a2446083390dda1dc484f8595135a09ea07cc1cd0afe095c95b86930d22198c32f86650c02467438591a5051226d41c0885b0c5e1cc415d80f892530f1c65341cd803a008432582850c0209648c58b21039a2c5c287888717f63dfc79786b91ef9244e0458ca691f723ec5e48179058e35b247dce41058e3c22470c2a916b5230630586908ffb349c72d822f1f8d18ae26c84e5179d16be315940688b34b6455f40c7818e11620f8c1f10b5d0ae615c8c528fef023460c47ef81a6488a13bc05b04ed1f961bd8b528fbb07c44aa47a98e5a262a23cc54908f11b0e0e487a88ba3174460f45f783e224ca2f0c1f5125114ce3ee8532886b2bfc7b84339803a10d421883b707c612dc0108257067217840a8818324ce09f4024c5db0091178621a83e3003a0f8421d84b70d860bc459088871e8630bc69344358bee005c13e82f1002e007425b8419086a178459088871b8d178600b86c2886b005c00e8609086a1b0c3f287ef00ce2c842f08b168fdf2344a2147e583be41bc397845f1ffe0f7447446c3804207322fbc01d0c160a2400b85f72afa0bc400b801d096e182c5908bfb16c517de00b801d0c1217dc25b8021039a14249b082f1096e129c06187e507ce2c8458b899b0d851f9600e8435096a00843f28ed3136a3caa376c2f10dd91f9684f89fe87930f2458f40f99dc23cf47958f3f01f23c023efccc7045e363a384caed19f1190e6828e2c82fb3cac6b88f3d1e8605f479f44a189420fb2306cb8501e22f4a2f0ca5114122c5464f8b0a85630ac415780ff21a1171e47d8b12803b007432189df192e178400b81510b020dec306832d0e121d9c87585c722162612384c2590e111c3e03883428e1307646584643803a178400b815106f61d8413e8259032e1c248858531065a2a1490b45e1803a008412c81cd83aa164c87d9201038301d407bc0710051024e39688c0803b024c12b801d038203dc2c081cd192e1834a0286430726244c38793ab04fa1782321c0f7039a1fbc4ef8093003a)) (q (ReplayFast.packedGroup 6 0xba4a2192f9051a0c243d9412981b600841a285b70b7204b430f85570eba17b40e181290e89036e06d82810631070e01083450b6e16e409690f90656486a096c2850c021d74010825f0db60ae409689830661036e3ae860100420d1438c90f901b64b441eb843a81b7455c3ae82850c0241a419b8021068a43e438c84d70502036c31185ed176620dc42d88e5025326044d940dba432188c33885b7050e16a4010806707ce0f7c8569283017606e40d881c312e20fd41cb86e9176620dc42d80950d3204a42ad89ad16660c54234823501b617ec60a87530d8222b440084bf03fe2af49da8ac2897f2c949da8b2c81b7146c0e780db0f161e444288809209e0e3c38f8755097e2f7a28dc51d0a361d6ca6d904e846b08d43e287930c42037c51146218f8622ac40487c50f26413c06d8a410b3b1d5436040db839e036a19bc503066d04a6358847d0251165638e8140866f00843ae8601066d110e0dc815d08850c66300875d00420c6419bc3450e310c66143875d0c0241a418c8021066e16741f282f10e0e17b4423859507ce55ca2cec3e507be04fc19581d5026643ec14b859d0bdb06ec104809500a1167645d81d512a222fc12d8b330ba2094a18cc3e523260a14300875d050e0ae4198812d06fe075409290fb052e071418c87350d52484c87c412d85720a14143873d0e86189419e80cb0c460cc409281d50b3a062c05980a71db604b400d930f04aa43422cec1d5024a189412d912727c90ae63ae9069050a008415c873d0e6e1d0c4fa8625067a188c31094570b2a096c6c88c4b106e518413c81cc8b2b0a1c0c6818b0166029c5fb9443052e25a215cc5630b72158c3ae8285004216dc133859513060ae22cac75d0042158c2db921b1dad0ae63ae80211dae097c5d989b50cca31f462f8c31057246e22b1c75d0ca1150e74489648a4303640e244d5a57247b417143899c661af435d8e6e84230e2410844c98eba15ec38285ed0c8a250471844918eae456463944658b82091221fc037245a476a20bd25d22f508fe64d823f18110e967ca8f8708423e421a6c4272a690cf63978af486273fac06f430b8e8a0c0446742c58a06065a14bc05301ad04160dc810485070c1410b41818392026c0c041dd93320c4a0cfc43f087a1c6a0a0cb091c6d03b6334850481b3125c4b740c98c5224443894073962a2c642ef8b0280df1f549094047819203a4064807300de011c0ee83428193011c05680c881971cbc42140c9a6fa011a051c121028901de1858cdd2349011e03b8046809314348c14047808e07740a181210246191ca11404780ee011c0a0804700ee421c05580b1012a08740fe874303760dfc1bd84b5096e0cc410483d5103a52fc2a3858313860362023c04700420124055807701460cf2052d44d1c9101260ee807701da23a4023c2830042011c1f08137096a12dc03b81dd009202c41db827f197a03b447680a506560d32052c331242e2fdc17e854f0ee24eac63b869704b6182c43f88870186291a024c021008e0f541f08137096a12dc03b81dd019202ac967881d0a8a151c2a4858301ce06e44b7827f033e0cc4052846511e2189c065933f015e167417e80c32756012452340a584aa02ac40e85830a8e4b3c1ea83e1138602920cfc02103ba0cac177821701f6283a052c077026e12d425b8331014a0bf49d58b1718061e6453785f50b5a08bc01c854314ee3482052c02127be33cc05240d985de12041688507058a18b2064c077008e07740768cbd04fe0f8425a84b7242e2fdc2a2854f0aa22074a7f801321b20b4428382c50ff9029638d80d8808f0a0c36783db050e1fac25b84b5014a011c0108017026e0c5403b84a703ba0324a7f80ed20be2264055907502d609fc23280af033e4cfc86a82fd05de0e92064c2870d9e12dc25a80a5008e005c09b831500ee129c06480e704fe0a5c46890d505fa15ec195871b074b4eac1708d0c852f01dc12a81dd096a0a1c36787d5037225bc05583db096e02940238021026e4f7c0b58297058a03ec1d282b724264eaa1d2caff2449032614386cf0fd6008400b8137096a01dc0ee80ed0192011412d88ed0d2e27a463b40d999ce0b14290859d07490296143801700ee077405880a521321114264827f197a0a0c06c87d50fd6105c4368769108e41e43a2825b13660c0478940d980ee077405880ed01920a0c84c80a5050e0fb44f1950510da1da2023c4d700420a1c00b8137062a12dc03b84a703ba0364283850f118e0a0c36f8491015613540dc84cb098e059c0b5827f04aa011c36787d50fd60f6c221825f0b2a41b42b190d505fa0cac9d58c03137233a483846cf84fe01dc39183ec89ab1b3c248c4b70a0e143c36f813703ba231c1438017096a01dc13f8cbd01da12443f594ff09aa120486d91ea892301dc0ee80ed0192425c65e827f096e141c28786df0506135c1438017026e0c5425a84a707da4f3c1dd93910a9e53fc6c884d508d212049428491263e2daa248cacd167212445d246c799921b1a436c4f722bd210e39b8714869b261c90b41d7811a075c2ea834c8427084c58b47e1908640423cccd2b1cbe08bc7e641b5836a3dca3b8c5450f311d7e2c193648e772f1491e8b448e67024c252473185b246e22b3c8b10ace3e8c2b68fa08acf15942b38fa4855b0d1c15647178ada) (ReplayFast.packedGroup 6 0x15b4342912307311dae77587db0ed51e1619a890c8ed7196461143038606261a36dc6db1b4a00b467147698ea22532374c87b1199196e17e8c608abf03cc3db44219912207400880131a65022e2b8901e80ff022c2ae841280c7157c025cfaf083a3e4c2108e5d1f5e4b447e780631f820f8c80c83d51bda34a47d3804b005e07a41ce822b1e8a30b43da8eeb0eda095477b807f08ca1dac19980ef01e61ba478e8487056a410c17e8eca80c7129c21092d11f9e39741dc85451bda00e432d8d2907e208847658063039a062460082f32a0d196e21092d11f9e106472e90191bda00e41dc8545094e011c1ec8fa711523ef432d8487248a3dcc7e7902d0f6a1db482190e31d95196e37490d9191a05c432d44219f5e10847e3474381e6196497b429d85ba03cc32c829c8e7f03d416e8fd719551cee61682df18891c8e08182fd0cde37fa1e9c2d907a51c7e775833304891b3ea76921481b3063406c89508abf1b3c6c744798e7a157a137c55708f107ce0f9826e88e715bc732434f82424dca02dc05b08e5033e067948882cb05941a7464d835a1932285c0ff0fed074e0e980470a151c768278b8e8e3300844c845ef80421fea2afc73f0f5111e62af84788807188c88884b529a60f149199067133e100c43780930bde16e44e4470f8ce23a3a37ec1d101c21d4c8a44415882a244c20746f78c9614c21c6c60504ce0e3230dc0e30f2a186a374c0ef01ea43647de46db805e00e466a451d9bd2147472c46678cce393236ac6d51cba15a472446d58ad615dc7c9443f8766206c3d086d5087d00ce019834102ee1b56005810a8aa7154c3f546cf884a3eba366c32706362d2a354c35b14b51a5e1c0837b0d2b011c14446838dee3cd479786f31e650a5636a8295245d19fe079817b0076044485d83b28cdb00844ce464783aa008402892010382432a07bc1d50042064c0cb90cb0106057401f80f68c8b10bc06d463f88ba0fa2316d03100fa4aea313c9d713b5188604a80de8c3f3cac7b986b91eed182655981ff15c9084641982108c0705ac24146018b8240dc81545fb8a9e15146bb91288be3086c2a886868bdb2abc4b542838e6a1cb43c182828af309fc00e449d8cda127228ec2d91edd146e9bc810a85af0b5c36645018656438a25fc3e1028d113e09480c288870cb4144443b8c922c7a1e9cd39201a0432050c07b0f921e144418d7f01420d8c17143378b8216fc77942b9a0924842151d16b11bd0a3603e869523da476a056c0ad1db506be0108501035d06ee2ae917081f303e400e80ad198a442c9be40f981f206ec2c18128837703e42c182c5103a003c00880410366065c386825b03761c1c022869311ca0f4a137c2e527b906ee332885b24ae09bc9ee40f99236032c13080f904b606ec3b081d904fa075c0c741bb81f24174130828d04b606bc0658337008a158c15183e3008e0a2413581ba854706bca35804522ae1bbc0b894b5094618fc15c854905461f9c0ea832b120d0ae6a5a84a312e50a3607c81af20ba0ae4146833787aa0f64a7142b9a7ee0bbc58b428d808a0cdc07c81b3035e25c4377817105720f8c14643378c120c6630185711f990ae6a358045162e0bbc15c854929690ae6178832b03aa22ec343428d85362cf414682b919aa331c6968c051a550ae6017901f0f7621ec33f8b40851b39846718a5f1b4903e601080b3014e0994a35905d0252151c82f871b015a032c06d80f907c606ec0fe8ee3043a09c44a841bb808a485a07cc71b28d602b402289cd22ae032c82e81290a8e417c06d891b004202cc05382650a8a40640c682610b8a249403386fb00e20c5423e802926e60a2c6008ec70fce2e3407c832f051103e60569157146a025413e80df0f1e1e4c3f6889501f22f0c5be873b176a069c5e340f9a47a2cfc39d8c73168d036e22f8fff07b20f548ca4045808a096415c80db01f2011405681bb17d615ec01087eb277e4404096828d0b910bb64a29074851b02cc010828d032601c41b0428d815a0a3215cc0db008a02b405981bb17d615ec05380210fd64efc2dd9101025a0f9c873844303260a360d881d90427095434141bb8be2036c02280ad01661c6c0c5818d0042029c13280b720ba1fac82f84d70196025407c915702e225444d683150376538c03383df0fe2117c76d802901de09f410942618e5a552a109c91b0296008417684d1135e0bbc2ad828b27ee09849f78a3501be1e3c3c887ed10121cec46f8fed170106ee022871b01b602b4059818b031a0084053826512a226b418a80b720ba1fac82f84d701f216a48ab84a707ce12d448d81bb04fa0cb4109876128d106ee14480af089e26ba057c2710fb90116022806183aa01d438740458376151c2bc81af12e2096c2a280f9008a01440b08021035a0d8460d826b015e01941ed8060846b011c00e41bb832e135c0d981af12e21bf416280f901b600848ab85bb22024efc2cb8599117206ec022806506c201420ddc3df008e16a43f587d5194e103c6c88a2b17222e7c9978b9c836706ec0d941c38e1a1c1c42385ba825b1c34383885b1c6103e61f2857d025203e49be801c81f315f409480f904b504a605b80b3103903e61f083e504aa03e206dc0210eba18041a2871921f2036c96883e107ca03e206dc021068a43e42dc85b7025a155c90d80db0252))) (q (q (ReplayFast.packedGroup 6 0x99447280bb012a019c8c582b722ae0814151956b0efe2f92102d18b02e22e0c023801d03ba16cc5c241dd9bda3f3472e81a98ae205020afc1d521f6191c12a8073019e01d43fb831503aa43ec023802100e200a4323826501ee239426b806729da558c8c5855b28e6059414480d506fe28ac51b8a3b142a28740d48a32828300e46264117839e51c2039c047231601cc89c8767051101ce8ab918b0d22011ca39801d01a6029c059802103aa1714038802901de05c403983e502960812039c117008e51cc8c59157003a161472794ed01a6008405980a704ca03dc47280d52122057c138827d03aa1714038802901de019c3fb8315012a05c419881dd0fc20dfc039833b12c60a8c1628afb0bba238c0a040739be217747d28e511ebe0b640394205923601cc2684117a9da034c07b918b03aa062c5248117203211f448d8b17031f1aac2fa415f84aa034a08bc4f528e6539437d872d2249034e028815f0c8d033e86581d50cda063a015c02b071200ac067918b15ad033e067802b15b6034c56586a1119603c456e84e709b212a43ae8a4515aa2b4c23a91110bf241a2069c02b0832033c023904f101620e43c98807114e2b6c3aa863313fa0d5c46580f109ae129c2548ad32222100c56780c10f5e49f40338095003a111c1fa845308a21c9c30c83bb256649141f88821042e16a444186c1297233ea067c02b019e0e22015c02b0d29033e1938ada80fb4ee414f853312f900ae9018ad915b6249c495804713fa2b5c0e885b305ea0c54196832f263a2aec5598ad300562b3c919873d019d00ae34f83770b66074428887510c2223e46399455265e3ff4015888f112a01a43f688a71072045c3608aeb22c619ec33a807d097a170c1028775253a1b62067c32d2222085c09380cf01a601c471a40cf896a0f1459986a7024e2b5c0ef8ad906ae050c03380750842033c2414421808e27f440c847701762b5424684dd09ae254c52242f595b62b642d9804713fa07440ef82f515660c9498e8ad3024e12d40a242f595b2077c7fd8add20de1cb439782f509ae13a427284db148a2b2c4d48ad485eb2b6c2d9804713fa07441ab932f22a22b3c9198ad309524c7417a86bf063e19c437a8abb0c3e463c5c6438b805211dc491433b962a4e345eb42c5970a2bec3488b870cf237c2048c57d07ae19c42d491770842024426b8503085e1c1c3868021108e23b494182c50d120cec12f89a70e8a1a6411c8287062a0a14140824f0bfe27dc54b81d1071517fe1d1838a8aa71d54a6d871687170e2c5e98b8516c243ca1c5c55314722ee456b8b8115a2310430e87550715154e3a986c1114a22bc844880d209e252a210c5ff11e102462be83d7076e0f948bb8090858b19242104091a3de0084223833d0842096c0488721058a1a242a9825f12721c2436249398b363492210c06f0eba1082313c62713b5199e6b1842b1d99189e3138666926f04fc49ad46106730ce410f822d1d950ce619c8e0892674aac704410f9aae043c721438d9a7e34f41118d46802f005c1c646f7802e1bda181c0170605036600b80d89243005c49d4687802e1a1a2f8c0170be1154e00b85529227005c49e40ad802e02b22a1c0170a8504b600b812c8993005c26441c3802e070a24ec017093902be00b80ae8617005c1854211802e0842488c0171ce50ab600b82ac921b005c5fb4367802e0d9a318c0170c61176e00b85da8227005c0894907802e3a4a298c0170a6123c600b8ab691db005c4d248e9802e3a12472c01712a1234600b8e74919f005c70f48c7802e38320b7c01702dd230600b8d1c81f7005c07d45cf802e173a45fc017117d0a4600b82908ba3005c2e848bb802e24da45cc017130d017e00b805e81cf005c0734641802e1902357c0170d5d226600b88989117005c4454877802e21da433c01710cd216e00b885a9167005c9aa48b1802e48e2429c01710a5211e00b8846906f005c41b4833802e20ca40cc01710311fc600b87f08fd3005c3f44269802e09a23a2c0170e89071600b81c4915b09cc81f4521802e1482443cbcd17b22e0cabb8a9890ff2fbc9379327179d21be158910690db09640cb4843802e24f4a0a48258392072c0238a2090131a24345825e8ffb005c0ea8934891f0eec24740cf819e00a23d9c0ef0f651fee06080bf1486283453847f78042315a3f0c2a906611f761b08a488f6705c42ee469783aa0d0a342c2dd08561bd4342436f85b200e41b7434d869a3ec420d8fc88843005c5d940ab8afa02ac058881c87130a14560438196d62e1c2ef8b8286ff28f45eb87b317090df61c48e671c5d0dee3178288847f382c12d421da3e20fb2104c3e5259906ce0238212802f06cc00b8bf3008e0f9434b801d1395076e21784208367087461c40178366076c6338017050e00720edc37b062a076a0d9cc6f18fa08241c0837d012a096c977823f088a06ca1bdcc3918fa0dfc1c0837b190a0cc415b80470512192c5b792aa843b088410e41b386f606cc74647838e0e1c343c141bd825606f23e4c761072209ac47e4341884a0d02292c4a90a491f1665588250e051f0e2628c2a8e87032c2b1402d805a1d0a1a0c5bf00fa429c8f683408f6f03d43f047b39a262ef238bc1cb182d1c0637a856d0e011a1634285410e2d1ea609f8139200d1e665358a688d0b) (ReplayFast.packedGroup 6 0x5848f9825500a107ce33281f30d2601146e441f58612168c10d801b111507ce33281f505921c3438393650d2601141d6953703aa43ec0f9818b01661fc401482a110a624d20f9c1d521f607d44b8912704b61a1c0f982890496260a164c2c9032d0efe7f5948a85931994349866505ce0b221dec71110d90b9612e835705c90eb60108592862f1c1438584c90a610b260ea91ef21ce254c91f90e910ce1a1c01f82eb00ae0c42002c0050ba50a360028ffc83c700143bc41ab800a06aa0ddc00510e50676344868b062d017e8a585ea802b017c10d401384224eaa004c57b10b6097a002c009194200141ed8014800b13945fa8009194200141ee8c8e801330ec004801318fd03f60ef92928027004c07e85150a22160c02184ad109220749678fd91ff2106465994a3192900560028c8e8013145428892ed144900160028ca10012145c28a8511095a131c0f14009801231fa002c009000a004c07e8c7f193a00542a3857f0af632cc6568c3b25ae20843b6882b102211d494f8c95084e318c6524015800a32740048c7f002a0f9c65692d710421db44158811033a1064255419d808e004c25581bb194a00746598475083a067464a41bb808e109c00e8cb2833b03f43318013098a4bec63186cf0a0a125438685ce802b03f40028c9d0cc6002463f83bb00262fd41f68031091a20843b692cb1056204400a819d196615bc9c483b3192a109c0438ca5098a0b2497d419d81fa1c2c38286f6802b004c28b851308320ecc29c856f07f232cc21c8c948013004c02180fd0b0600541f28cad00124b5a00ac013008603f42c18bf5091a0026967882d1fb22084659841907fa3252002c00518fe005441f882b01fa004c9688ca50b06145c9678fd919664c6464a40058a2e144c28a819d08de11b40028008833b145c28a883d0ee6207c40b83bd077e14dc99d4015a93e309a004c0090a7655341df4013984e302c00980370a2614440dd8cb3085600546528533181d005600981bb196615bc07e8015193a198c60585170a260a3465683ad191e067464a8f0d25f60f145db43ad9816004c01b84bc851b03f400a8c9d1816004c0dd8cb3085615bc33180370af64b2c37787070e1a211c0108c7104be05dc26a828d189e175c64a41bb81fa005464e866325fe302c00980370752144c2888429194a05e42778861102e0eb200acc0b002603f4a4f8773102e0e64659857f002a1c44255841f192a4b0c325937119590056009949f107e217c1d48c0b0a26144421494a11949004e6058c7f184e06ec0098c0b194a05e400a80fd0a2e144c28a83cb08462a3c54684b129cd108e6058ca502f203f4289851504762a0c54f842d29ce32cc1f18cf500390f2e0bc80fd0b06145c28a8511150e2a4448b8aa1084610b464a8cb30b96024c919401581fa160c28b85130a2a14441db80151522245c5518aa108020f2c91840158a2e1454545823b1525004e0098c270a2e144400a8bb9085e03f42c18425078a117ca6380210cc60c5a212c42f0fde0d2c1db80fd0b06144c28a851117ba274c3348663062e191200ac5130a2a13c400a823b1781005628b8513151e05dc638401381fa160c613882d0ae6004c00a8ca1294a327433181db28a2317464a8431084a14b4965442581fa145c288850f172a1c442128cb2837703f46138197037620b42b9801300823284a528c9d29ca31720ddc0fd0b06145c28985150a2210bc27c84ff076e27645df8bdd296206ec944843089cb30ec1178cac898f14dca708848884315a41d843fd9056528a164c4950e1a23020f1c5170a2a14442568849109a1db440b855a81fb08d46598cb701fa3274a53883b1136195c61d88cd18e103f61fe82c91816139463f843d0086145c28985150a22076c40e854d01fa2ee45e58bc308ee06ea07ec4e518fe0ff41648c0b087a010c40e857d195a32dc28b851501fa2ed42588829194103f680c843d04760bd486c8421098e03f40f188b289cb32dc61d83fb184d107620c841d192a1346074845887fb32dc11a8cb3194a0ff463f842709da218440b84aba53e30ea1fecca5046a32cc65b82c91816010c1fe881d187615f465684ab19420f8c1178bf4895712ac1178c8f07b22fd21fec4190866217464a42c9846a32dc65982c9194a30ec2168c2702f230b416f891e859332dc11a8cb318760ff463f80370ada10ac1d9881b0f7e025427a8c9509ca327489a82c909a10ff62728c9d03b6325461d851707fa20bc3df8c2d184d13962728c7f0ae63284a53883d1096145428884ac8ae70f841f18cad17ea08bc61d44e5806e10ac45144ab8a2a144435b84ab25ad12f627284bc8ab74cec1df44f589ea302a299c81702f252da27acc7f0ae60672214cc0b194a10a463f44e5a0764b5a268d4f318b112f62b78ac8891b145c28a949c88eb1074a5140ad831a062c3f880ac884311f486c84f51919100e3338eb6871355cc1bfc0b30fed0dde03a892485eb319423e42c591c62bec577835d16310a8e02d921680e712dc039428fa2ce538a102c00f00320a3a0afcd37045e39aa039d18b22ae51cc0ea802100e6033c87d956301ee53b4033807504ca191c47287f7012a02ec18a815f040a16a41ef87eb224a417c3a3872f08be05445bf8b7717062dac31c8b86840b075487d80cf00ea0084038802901de)) (q (ReplayFast.packedGroup 6 0x11c24241638942485c07c827d072622e40b08162831f075487d828500e6011c010953704fa41bc2c982ed0e5e01c41ee807507ce04d41a1836100520a8c35781930a0a117c262834f0a220a8434884991642063a288c0210b26075487d82ed04fa0f9c95389348a071d84834415f82be3f4a280cbd117724b8c5c044ff96fa2ed49718bc489f31ae4730407d80fa25f20fac72d03e903a60748842860706dc18144c78a8a131a137c6a704dd0ef61de8050805f00f401744f58b061b22156c1b905590bfe14382fe89df07b430044ed80763fd200bc5f3002d001631b800482fb53640be44e58042238226fc3830e3913562aa85fa89a700842f6412d8af604b203bc12500ed131e2a88928855b06b415644bd9b4a08b46f644b184e222ea256c68705dd1196392916c80fb1ab403e43d58a0655f21b1c01d0ac50b363948330846308c45184085832e0f52041c5750ae23f42040c0e9282a210c04080831176012c1f2803f105a1bb2025c0e91086012c16691b901d24b64a0a80790102020c00e804b191a116442188bb059a3cec0428ef11b120d8c6ef80391eba1f2c788866f08ca12b415a822d1f420f7c9228c5c895b4614a28446582960bc480f82b30e3e1ed21b1cddf00723e6462887971dd6087c11682431d7a3e8412e918e859b03a400e82d31b960b64799404b81d2210ca0a804b1b9600e42b8801d010a01e422c8b5515020d8c16c92ab059a407a1b1c0e910863cac025c0e9282a021403c845900962a04169857125560b3480f80391bb50b3642087b50f723bac44185e91dda11941b18f54809703a4a0a801d010a01e4421845900960b34255c2d32371012e0748459045a012a166c8410ae23a746ed8eed059a00e43e5901f1e1e1ed43de8eeb217e11941218c51066609747c692c52326235a169c2d3059a374224ccb21092f0bc458b448d8b6e2fc2242c02b14122c4c7c58b1488ef1c5428744758c920022237ccc313ba3922236c699139216a42a94439a31e513c328408fa522023c0e243d58e122a021bdd251048e3862024c4b700e6012217fc6250c464e6a152c74f29ba55620cac2ef132904c617e837a813f0f9418e83d907c6011c1f2804100420bfc098909b0f5204cc09c8071230601cca66872d0512490c1528029013e056621e8906813f497c0399183299608d415b83a5013e09ac13688b110ee03ec28682ef076a1a343298f6f032a3dd47b98e3d0b1a00d453b413180e20f5417f83e50082008409c82ef0b0620b43ee8439026214044568879137d04c617781330042372415292cb0052056443f8509026110e61f29073008e0bfc020832f003a0a241ea82ef105a374415b850104d626fc1d286ef0f0610cc7b88f651eea4b6c71e43d585fe0cac1f2802106f641ca152c0470c82244c1d2416980e204e40998047004205a415285e1124200a404483a486f701c409c821504e224840f885f085ff0dec17f858326ca068417f858307b20f8c09988d30fce3dba17fc3e305fd0dee1f183e529961a4448a431d9ee638f41168f2a85ff0f9448a42f5863e4c72176c14705a300841bb42a3804249243fe425984fa094c1d241f180e201d40b441d983a60e8c53c41238802534a080c03d13d9039e01d803919c1036623b834e818f04049d9406581b204fc09b80e70246010c01080c707aa075443395170052254c03240e781b2031c021882d2582039c2a2805b03aa20c49ba82ee81b3010c1f1882d05e2039a063c0470086323412c92c107c620b42a480d902461c6c24184b7018e04a2073c0d92582151c82f812301ce254c0f8891b16062c44585928116222c0c2e384df22ae2c62073c123259e0364073891b063a04a60948fc881cf4b042a482f50906125c646810101cd048e06c8123096e141a009c2b700262c820a4c91b1cc2369472f8e3d18b6395a091c0d9096e03e428240d9829203641dc854507c20a8a06cc14903b2010c4169019031a09548c288e505a2231c06c83b90a9a0d3c09189a085a30bc417780fb05fe0ad214ecf751e3e3be46f78fd1053a3ec20ecc1490772153480c8043008e4b6405c817f191a05ac04081d90a4212dc16841d98a560b4425a90d88293011c010804307aa052433e92d9191a298426987350cd64f3486c414987aa021c0bf88dd12a6064c0ec8fd90a8e104c17690ad06f504a67b88fbb1cb63f2c32b88cd11421efc8548c2d19ad044e01c82d9186902ae055804307c20f94010857d258202a4089832f0291044e01080430afa4b0405483e507c217142be812925820ee411e819f1fb200841f281ad036210e42db86490c9e0a042f7890310fe11b4089832b14c63464720822b1e5d11b65319224887315f471593bf042510b692f8af082f31e1c85f8179085a146a0b7c16f0435058e45c8163022510be0e8861a885335146ed842b1bdd10962228d9115010bee0ff88b50e4e0bea211c27f02fd008e8f783bd0045107e383870d0e891076254948a87fb06b4ab843f984e203ea1e5c867074b007412d434d83be049461b431390321212185c31327510b262138e5a805f00bc66942a9869a0e92125c3610d5d07ce00f82a904a505761dc825a81af126446740518cca07cc3458051055e0acc0ae801b003e15ec2a281d511ce064c02d870d0e0e4c5449a830b04ea0a2431180d680a3) (ReplayFast.packedGroup 6 0xa5476f826b12cd0a562e085e31102221477587b1217e001c9b6829510b110be0238ffb05122e0c207807d16be0adc02287eb153215e41ad84d3171a38ac2d3414d829a054c9d28b5e884b02b4212442984fa10965c1840f864e2f5a1c7c289231e513c2b1437f8496130425d90c083df030c04f41e983d207bc710437785fa1b8a1b1c39104fa0c0c0a143119caa08bc7d742918c9e11d20cdc0ff05dd063e0c783f080d72e840358b6b04fa0a445d1819b173a1d4c0358b6b050a00ac0238a2b173a07445cf91c9015a472c540429180d62dac0238285233a09f4462419b80d6480c5b5406b808e28ac4c98383039e2e842888c1710061fd4035918b00e6078425b8b9f19460a2454092e3172218bc06a94cb2306012423184c71746132c20580151fc608e412391c716ad01ae0358b9d0a220e0c4d780f109ae0b8425380f680d72e745d080471456073c2888c171016414c3aa806b173e069c157819b226e08d45c8867113aa135c87f923280d70c4459b8ba1008e28ac0e78511182e200c8448807114e264c0358b91291a0a04015406b8d3e1d54023862300d627548889233052227242d485b90e1e1b02035c62300d616a41b14311973a2e840238a2b039e144460b880b20a60c445cf837706f7129c9d44377973a2e840238a2b039e305c405883920a61d541bb8b9124f6275492283bb050246c401543778eba2e745d08a2b039e305c40388a713264dfc4ea8b99263e31a426b801d0ce216043894311973a2e840d3819b1722129c9bf89d4802b09c44738014846f06e48ee40af8aee44d40a087bd00161e1c05741a98f420432092c2e70d21033617388da815f10ac8ed407f80fe02bc06683e72136011c039913901d21cbc4d68212819b00fc023859b00e607849c98906815f0f9c03f909b008e0a240578249019a44e4397845b04f502be05783e700fe008403a81e1137502be1ef83e700fe426c023828924be08d401083e500ce16a418a87a900e601d403894cb23061d1c395872f0fd600a42098d91084a2094057890903fa06a41bd8e8d024906a61f3807f21361ea4395872d0042225c0818d430a19049615b8d91104a0c54057838f100e1f0411b92ab1ea902be5b98b6916e25154510407f846a01fc09283e5008e02bc0568230815f011c14483e700fe011c1f281250462029c0b8803f04aa0084038837f03aa0d844d08921015e03bc13a81a90fd63f8a0d4c0a527b63a741e982d903523e52118c4590096029203fc125008e0f9411a8d9111920f7c03f801f1e2a1fac209925f04620a241c980ad11da11da118c3e5024a08d46c888c907be01fc00f87eb0826497c02383e700420ddc287919d051101fe1f2846f024a343c4648d9100fe166c8c9925f0a0609c43f5906d081e263425c84c512422c8421487b707f63e3203fc12507ca23246c880210fd64d04118807500fe2482118c3e5024a100c023821f04610bd63ea87eb1cf508c600e945e84230e441084125885e0f7c02381250462497c44f4125a0da165c2bd93bf22021fac0238021024a0c445c689ab09aa44ac028812d150203a43844231885e15ec023802107ce0f7c3f583850ce20f9403385a9093e08c428e8cb484632ab411884ad063e1d4434f86c11156222463985fd03a20bd2256cbaf0a262e5a17acb9305ea2e5a24fca1316762ce42898b34885f10bc28a87d500ea0adc1f383df008e00841f28133065e0a2465a84ad01a20bbc081849f13a912b609c832b124207c4256451585e210be1ef804700ce16a428a8b9124be246c5828b07140e2ac4309842e8a2b011c03385a9173a2e7c2898a2a885f02fc217451381821844217445f8866117a0e5c1cb09ba1e8a288c3271741140e46484111b2105f6609817d0a0914062bd81c383861212155c5570556094a03bc077254d13fe04784448933071440c860284df0edc13790f6890b26fc836445b851209ac1d243cb896a12021e3c56b04490ee6369858e86cf48f4939852484c3098491943438a0213fc98e8bd7170a19cc5de42eb920a14ba157c3270b6624041c7872729b5092e8bd9235230108fe12483ca84375344a9683d713910816010824a83270cac175418f80ca0fb20b1c9bf0435041603a80ce81f312a47da8cc90a4903b6010820481b31bd41b840ad84fa075487d81630c8e02cc067818f026603dc0c581c5050a02b40828343031e058c067832d254e0cbc06c80ed2756182475b40ed81b2075487d81630c8e063c067813301ee02b4059802100e200a40c581c5016e0cb41978235050a01cc82380ed0fd601143ea823f0a0903b60c580b701660fa42c283c508b611741e3819301d903660c78163019e0cb495381d521f6191c059802100e200a409980b701ee0cbc11a8073041203e41dc90190a0a151c06c823f855e18ec12a823e81b301cc9d580d90fce3b1a082c32d065e011c01092d10f3601bc3b083bd0e0e0fa408283c508ba0d9a1a1c1d521f6058c32380b30042033c038802901de08d41a191b91cbe50ec6d2434383aa0a1411a818f02c6033c87d864701660084038802901de0ea419692a7065e05c41a185dd029601bc9de4343923601bc61942ed9ad20b646d942a395d2284455c87d11645064e3b0850304aa47cc2a1416384fa063c19781d5050a0cb409f816300de246c25385a900e6)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c36d83b3102a220c01286ef11d102d61f08f951bde397c94f881b0f7e34e47ba40a187c23cdc01890031dc215bc1d78815014235c483a84571c5902860508f2a810b1fac28090750109024e4648084802f2f5c05a801701262f6419d869104fa005c58a80b503be0c94064832d1e91032601581151532005c58a836b01922d148db81ff16be05b445c8eb481272f5c06480b5022a2a640238a3b0dbe024c035827d046a026c0158107216a02fc5e884d70df9032605a8017162a011c51d8115153207245e6815501922f5c192809300d6467404d84e104fa0cb40158b45017e07fc34f80e10d861e3c3c687ed0f4e0bdc161818081932f3408a80c90a12045454c8bd909c6005c58a836b06761a447bf40c9a40602d60238a3b022a2a640e48b83002e2c541b28321070e202c82980b517a203240e58bcc819302d40238a3b022a2a640e480c91706005c58a836506420e1c4058793052a2f443ad81a500d645cc431802a816b03240238a3b022a2a640e48b83002e2c541b28321070e202c3d581e1096e050c5ec80b5023a072466883868193011c51d8115153207245c18017162a0d94190838710161eac07c8bd90192078425b8142819303e45ec811515322f4409184e700d6182c08a8a99008e28ec5e884dd179a139c035812f012a005c58a8b83064203c425384d703920d941c3880b1072414c5eb815301922f12097c0471476045454c81c91706005c58a836506420e1c405879324fa47345dd91730055048e5c18bd1002e55e458a40f99706005c58a8321016a03e44658bd081f3019c00b84b701f10476035823d09e20cec20740f9859a051a00bc123025e2f1408e8bd7063e005c5ec80f9022a2a645c1917b100e1fb40238a3b1006422417d802b0d4a081c91e880510fa1fd440587ab016a0da43a489c5029a4d845af86d30c2e471c0d18293206613ba0a6c12317ae0c7c0978bc5002e2f6407c811515322e0c8bd88070fda1a94103880b1002011c05a8369147607244e08bcd110e4604260837f054a026c47f40f9aac604bc5e28bd702460c7c00b8bd90e920adc0238a3b022a2a640e489c1138a2f4427484a901f20d9ca878c910ce20074145832f16be3574341412f824e12d4097832f03be0512097c1151532005c5ec812f17a213a45eb8123063e232c5c1412f97ae048c18f801717b21d240238a3b03c212ccab18b832526019c3d7823b1775048e5a28123061e2d7c0ef832b002e2f645eb82b7022a2a640238a3b13822714ab1827d20de2f443968c91202a129c254812f1789048e5a28bd7002e2f643a4811515322e0c05a81232862221c2d58b5e8247005c5ec80b5022a2a645c18bd7064e2d143a480471476072404d812316be557c14f4123a2f6201443e88030fea202c3d583690da6105c1dc91c7125e54ac81982cb0fc640aa05ac1151532135c274823d17a1005e7fd8b8317ae045454c83270e2e202c41c8021243a2f440a6812311962f3425384a909ae139c36f8bc500d648ec1378395002e02d41e6838a830b09f4015415397a212a40c2414d97a2414c08a81cb1531050e08a8a99008e28ec87784f309fa135c5e6929700d5048e5eb838301e20c545958323029a2c5208ac04703aa01cc5e8812317b202b45c1837b0a5204545af91f304aa449a091c14317ae011c51d807317a2074409184d70e9a24c429341238246050e0568b828247011c51d807317a207440ea875b2afa01ac33e8bcd09b2149c438880d008e28ec91f8b5f28ea0456023835b06ba2a645ec9157084a2f441bd80f0819309bc1ca84488127011c51d8ffb03ca2c545e8809309ee2f348ce827d062a0cb40158bd7168a02fc0ff80c910d221943f69089253a50ac1318b5f051608e48834093876e2d7c1da8ffb162a1d840498115012a182c8ce940104fa1c6c18a832d0dbe18c433888fb168a15845e6411583be0edc5af80471476024c5dd80c117ae054c1ba83b503ca2f440e4802103c61b0caa1811509ba1e445e6886b0dbe4ea491d84a70952050c076842f1789024e5eb83b716be0ed40f28bd107de2f3436f81230802024c2668bc52462211423484a9091d0fbe26e8f70876f08d496a43b586b60d7c5c18ffb162902d611a80b508910e560238a3b02462eec06083f508a20eec1ca807507d50e5609384a30e6a1024010838b00e20faa137d111024e00841db83b51c460e5454c923b071613a413783cd17b2101c00b4185830e2f42064c753008e28ec0e893a90a4e53e425384d701ee2a62049cbd70ea621a441a80471476008436f84f7247606141fa8401080e2eec060927b26b2114c25384a90776183c5e29243024e444413780930e5a1814064800907de01c4217c075071506165eb875310d2011c51d927b030a06b427b8c830dbe48ec5eb8835100e011c51d8021094e12a45e281231776030400b83bb079a126c22a838b0c1e01d43f2908317060c54827401789ee44440c281b709461cb439e801723dd10a61e284012461103e1528bcc86f7129c1c18a3b051210a4067904f1196019c40584d70f2618840cb4295947641645dd414d808e3fec51d8b83039e103c1448bd7182e202c40190530f561fd4217807d16be3fec5c180471476073c2bc814d1532455c1c4837b17a1053612e82b70dde27044e2814d06b63cc479985ad0b62) (ReplayFast.packedGroup 6 0x27c1f2806f05b206846e581239866036617e92a680df027c02083e500ce008406c8287024609e4953919100ae153c820911104aa1a5c1f1834d299a095ca338563025e01dc6e58f41057e0c3403784c7155608341e487fb0efd04be953864105fa4f62091c021126a30cc11a86411392095409c88f302ee047407780f300521fc4091812d9e3a088c7484123923a142c15586a2823b05042b581dc81b3027c1f283d9022a30cc01c811d126a3b2c7d38235027e013c2c88fcd1d8e15c480f87b50f761db43ff804707821c0c82182890c8211347de848704aa0e0c1c88297103231746c78fcf02ee036208ec0390ad6088c74f901f0f761ffc11a8ecd013e011c144864104aa0e0c6b1817706da0dc419986ef0dea096456f8ece822b4a9c02383e3069a0a22082ce49022a3e4c082822f1a3d041608a8f93020a3bb4724822d1daa3cdca5d9332822b04547ca8e4900123e5c2ba81051dda09547aa8d7d05b61bd4a5987bb0f7221ec441811d0c6640a420c855911921f0ca258f8c823b04147768f551c9200247cb82551afa52cc3dc88830f7621ec08a8f9505b6047403f84190e01047668f81151f2a00247cb81051dda39247aa90a90f6a1f6c11586771e6e09ac61090d50506006417982fd1e1e0a64199825323b220dc3f54115820a095c7764105820a08d47ca40038cb2000c3b591d2820b39246ed8039020a17042b88f5505b2407c3da87bd1dd642fc122800b2591041e09f8cf0820b0ccc0828107022a04747c682f1209104767248f971152376a08acddb020e3e5c0828333022a3e34824832b258904567248c2d0f7621ec6558f54820f041419980090cca041c79b82e726623b52083ce49001208b47c941059e1e0cd47aa40f9803a051a07bcccb1c1d02d605a80f71be20b6c66640f785b20b7467640b59ba21fe416f8cde81231a4c90d8663093901be6b881771e55002600e8031028e0f7c1f28071057e008405a8317012203dc037864f0c9216dc856800904aa257c2e6806a80df011c01080b5062e15ec03f87eb277e01bc0968ffb0426112a07bc031003a051c0388091008e008405a82bf0af603dc9df806f04f6053a07bc031003a051c03a8047004202d418b857b0c9e19242db834510b600244d3804504b62ffc21b8e80812315ec3d640318af600c40e1809081e300840ea8105069e0a9a048c57b0062011c11a8315003a16a43ea85bb0fd64efc2cc9111242626fc15b832f01ee52bc14480f1012206c40df919501aa082403f8419196a28d436283a3068503c601081ad036e432c076820900fe01d44de8440812300c402387d524260cbc2bd9101277e084c00e85bb137e166449080f101220faa078c031008e1f54909832f051215ec88093bf04f60924109801d0b7626fca5786ef01ee0adc8888599004208d417a87090d8a29fa018c031004202d2018c0450b6e03c4344832b008e008424687e90d6208d4018918b050a0c542bd86710b5203e408e8b8b144e29f459881150a0e2dcc083809b16f249f43c59089291a0a045634115850a16a43388315046a03c415b86890042123419587e901f204740188419022a0a041418c1512663ada08ec047050a462c2d48671062a08d40788689004212343f480f903b21a6401884d702262e0208ac01d25a20242089c7530d82332429340f98fd203e40184107881610c207cc69909ae462c02380f9039e041c4658bd2820f167463c8c1681f328f423689f681e316dc010921b0521039e2b88a8881c3008402187dc816b15ec4df8adf052216ea050c70d0d210216060861120fe461a012c0e71b4500761f08025003a02842808235010902862db80210142155c14840a187c20094010801d091a09542e6408584aa112a012c3e7008e00842bd8085277e4404242806f062e0284280801d0af644041f3802481433fec7598288810b192432788e9008e00842db82910fd2192c36e85d9003a47bc21b83a4804b106405a80e10ced00761ed8021096e03c400e8025010a143c28387070e1a1314233884700122024311806e810b03c40228adf137e00841488500804b0f6c00e80f1096e00842bd817d1b2e118433181b9008a255a00ec0f1010a140407884b70af605f4383870d108e0094023801d07c2364401082550c921764148408581e214042db90030822011c00e83e7010a0284140825b25b20e8483b88992885028607885010b6e008427d80a0810b03c425b80850a0903c607884850b6e03c401080a081e3008407884c9068a2ffa078c021004a0f842bd80f10ec20c5c83693bf1192165c15487e5010e2302078c047004200941ed83e1062e1fac464828924be032683a82a881432b7c1484085808a141a018d1ef0fd100961ed803124be08d42bd8021016a009483693bf0fd61f542cb834b297e105414487e5090900c61f3857b0062008404280a10ade1b6c1d9881511063a0c2cd9101052218cc2de85e4814300c41f383e11a3e08ac7244085806208d41f389b6806308d41f383e1016a021468580a11e7a16fc79b80310ade0ecc40a88830a46179432186ef0c660adc89540858042009428083e1010a032403780e18ade0adc17392ab1b4a396c71e867f1c4103266ed8e491f0e3e440898f54804b0f9c1f086330c92193c2db80090b7a1b6c0128e4924360adc5f340258ade)) (q (ReplayFast.packedGroup 6 0x2c480f87b51dd60a6c12083350666340c17e8c6c81630b6468a408d846a01e41178fcf011a0b647b9408d8b0615c480f90a50f6a1f7c775889d1fb20c4203cd17f1f99009e61687b911061ef485f87b51dd60b7c2e090a504861f7c005807900860a6c8538419017205c4088400f846a000c12e81050012020c046800f19f60a041eb925f0186009c07582211a5a0b7c4498f2701623482075cecf05be224c8528ec31ac602c604387eb0161030e00786db04aa2ff448d901f0f761ee443d8883018608847608ecf1ac61cec38040c39a5a331c38083410832400c69040b18866104a046c57d0f49022617982fd1fea3882037c1cd001202fa00cd13503f63f32008cef7045e3402007ccd51b4a08846da400380420414037800300ca003c90b8bfd001215f41f083d712363494008909b050a1fac1c2832f0fcd00461f0857d001208d412a86950c92193c4ae85b70022006412885d5106e022417786470185022611a8301258a086c2e8401984be20cc0ca4011849e17bc1a38194801f019400c858300120a6c3af81a101120234007882d00224bbc78986610a31004620c8255001208d405886330d29003e007801120ee153c2a8851904a502360328019011208d4a5d800904aa1d7c0d0829b0db606e465e82890c6642b4660808d1b9226fc05890770832003c41640b18db602c46958ce31d7e3482058c311016208bc6d28e5f1a9e15940bb862c8163397475f8fcc811b0a2431980090ebe07a411a8691043a2c5c377838f0ca6003c4168419011a0c440588e5d1f9a16fc07340b1873a16c411785ad27e2397a046cd291a56338c69085ad14ed022614183910726022445c890d06521dc200cc065050600641c883930112060c45c408983ae060c2cf401980ca1b6c044857d07c2435417982fd0162432c86a8cef184200642cd8255046a4404324864f12ba191c2f780c281130194a5d829b07e2022417e850b04ee2262044d4bb07e203ac044808d113103ae023828929760bbc12a823528ce1d0c07582350e860fc4253891b062a4f740618651032e1d8c26b8d0c81d70bbc1a9816117f5019625f81cc800701bc0828065000600240e64003a8864e4411a80c500060386a7b8f2a818b26dc7a34003817e0bc448d86db0ada031466a8d0119c6170444880030f76340c43d86d70de1031605f86f50ada0bc448d81cd0db6031406e86d7005903766d2873f1cad03162b6901f04561eec6e58ee110f617040018cab1e023cfc1f081bc817f3984696822b1e9101960378021020a08d40328009018a33ec5fe80bf0dea037205fc23500ca002448d80bf0156096a05fc0bf001208d438d857d02b902fe11a83151572096c04a80bf162e011c22182a2817f0a1c1428a11160202fc08b8755162d00b66d2802d1c4103764778e60818b0414004891b0afa1b6c11a81fd0b36463c86a93910506003c00d82f305fa33bc1f09101162e20dc21d895d0d9617dc14e80b1018a03746f840c58dea031453f825b087a207206ece611e423bec19b94371f65031635a86b30dea2ae40628b0c81633ddc7838ff51ba1019611a92172722019417e9325042e006c2a8865b056a122c03b825b01ba1cac9318355035a063c058843d033e0a248e286e710fe04a206ec07705fa167c11a83770ca203ac144407785fa0e441c986e280cb011c90b829b046a096c03b828928ce27341a8806501860bbc19589bf042d019605b8065019d01de11a825b008e068490b829b07220a140c18393065e02b410a88fd162e05fc96c8691054610f414e86f50df2057a037c10507ca01bc06e8077027e038409c80ec81c30f9406e807701fe30cc11a81a1013e011c070828904b602b419780e9087a37140bd8a5081c304e411a809f07ca0a14a33835104b6273416282ef01c2298a07fc235013e0f9445692a7232204542b1832b0a8a0a14a338351089e096a03bc077126903761f280ff025e0f8c06e412f827e036476340ff87ca008425380dd01b230cc06c823507b204bc023814f05120cc412d81390266219c17382b7008e08d402083e502d201c4962802901de03fc07d86af05fe4a0c22f845902e204747298e571c1211c4730414f894e027c1ec909b065e04ac0be82d90fcd04be195817d013e0b641ec84a7248a0cac023832d051253343f340dd81ba027c1f289351b9638b477092a7022a00e416c83070c660a1c0a281d5046a0e947a3808108323a6a06ec09f00820f941ec806700420c5419c84bd115a4a9c8c88057022a0c2414393cd2316391c1f182bf046a1fdc1d284c70872158c04a874709ca2aac1068b650e721fec06e830b02f60f22037c10500820f9403783150672095c13c92a72322015c08a85450a9e15442b1807703e60c3426782b280df041404f804107b201bc7168da51ca604fc72c812f1c12053c0aa817d87ca39743af816d9cc2246c95a4155827e396411a8e5f05ce0cac73087c502a7395c0b492c4829f01bc716812f1c1204fc72c823507ca0f647298e2103421ddc72b814f05de160c33192cb008e130ca5a864127ba4bbc216887904aa0a5c144844707220e4c27b88be829f0f9472e83d91ca604fc72c814d9c421ddc72b8143962e13d435b8e60825f08d402083e504f24a9c8c88057022a10e42b182fd0656410412a869728ce1d941a981ee80df) (ReplayFast.packedGroup 6 0x8d431983a9005a31d420c80a50592021c6b387630eba0284282850f056e12e426281710106395a01bc2351cbe000411682351e8e16a411a820b075216a401b8281020d00de11a917e8067022400c8235006601e4013842b25560b6414d4033806e002411a808900660fec6f74033885600ca01bc009075208d44c6803392364aaa00cc037003200cc1f2809ba372041201bc043003100ce00c83e5020a08d400486330112397c7308d0f0732205444190291c79006611a80890032397c6d2800108560e6440d87a10f1200cc71e4019846a00dc14080191bde000410592a705fa236478f401980320224046c42b000100d61959128803300dc1408019006a022e9558000806b048c0d04019846a022c0018037006a0a0400c81a105b203648394019811200643de8787011a05dc04f92ab020902369bc8140811708d40448e5d1f9a37b47b982d902ee02bc00040038ad6000a01bc235011200dc00083a90fe62624116945e806f0a04044808b046a2724a338633000200dc9de83b3103620543df8883011a026c72f8e2d18ea11cc2f3853d1caa1bbc4f3847b126a1ae495391911cc24f2c894409b846a4aac49a82b7164222b48c885632251023672e8f452a9e0c72045c2350c66022404580370001022e00093bd07662054441808b20563f3472f822d1e8d022e70b8ef7045a3b82044cd751a9e02240004041a05a01043dd85410dd102263988d44810703d40728b5080f7026c90240658606075c0e2404f87520002020c6f501cd00e610f8cfc805b38f472f8e171cc21bd42e08c3e801f0ea40a5856f0ad200247e6400b8c0e50e2003cf730dea3f3a001c5651cbd0006001825d06ae0414007800b000e00b413582711c2e015c1ec83e31c7639641f28e5d1ca6162c6d28e3d007238b435e80411cae12246c18849109e1db43d080010785010665d8e590286397201cc05707b201041f18e3b07ca3974729858b073608d409881391242397c710816b0aca17040798335184a4cb432983131cad00b60828003001e001c1f2800b1cba0f64729804104ba0d5c49a8e09046a04fc72f8e590aca38f40168e210eee395c09c813300720bbc2c18663259601c440e86ef093210641368e1704b61e147ec8e5480730f9449a8e5d07b2394c09f8e59029a3822016c00b027e39641ec800707ca394c6d2802d07b2394c09f8e59046a04ac72e816d02862c5c2c186651cae16cc172868f0912158c58d402d80820cac1738e6108e2054a003c3e5001600b449a813f1cb200b46d2804107ca0f6448d81a10b06199472982351c120adc09c800701a21c649ea40079c7a397c12e80ef020603ec72b826d0e06385c41385c10f421f3c003824106be042a016cda504ba0d5c71e81a1059e04c4716400b87ca09741ab800b007200b409881a0805b00b4619403987ca002c09f804f00ca30cc6e2803907ca08d41058571203e1ef485f810d02e201ec479843d01d101ee0bb809e80cb011c11a804107ca09741ab826b04e2015c0988921027204cc1b0806500f637bc6de90a502b2351203dc04104ba0d5c02b83d904e224840b58e3b02620f9411a807b01de03cc07a847f1e2d01ee01c92c9078e1e747e687bb011501967e38deb1e3603cc1e3404f8016011c11a804107ca09741ab804f186637b46f7826b04e2015c098856b1b7a248409c81331b860d840d090a51a8a241c21184191bca027c37c8784809f002c1f2825d06ae019402782df275604c46dd404f801608d403280830072010412e8357009e015c098901f0f7a42fc964807b01e63c7a03dd0bf00724b240bc80ef01e635bc4898028809f002c11a806501060f6409f83e5041636ec76386f30072407c3da87bb0eda21ec7cf86810a8214fc34d86550d6e1ad40738ca91f4e3b2c146804f0c220f02032c039001608d41f2825d06ae00b404f817b00ca0b9c098820b0ae21be480f836f0f7a0ccc85f8435261d019611a811d008209741ab80ef01e603d4068812d1e2e248402b86630c05002e1f2825d126a09ac11a8011001600b616c809e801700e4005822d1f9a3bdc2b885c1203e1ed43de8eeb217e36b4121400b80723b847a38f450b8215c480f83c70f6a002c0ab4011897a372a007c10500ca000c082800f011201ec72b801119c608d472f80091cc238f437a891b0ada352c016408980f6395c00880091cc208d472f8da50156353c71e817706821bd472a81db0e36065c54e407b8022002411a8e5f08d2398467180dd1c79010e004891a8023338c36d825d242e09ac70b801100f6010c72b81a12126063c20c843d0866396c1ff8e5480f7385c0f682351cbe36946a7936d00f61f343c380431cae0e7c07a877500d202740bb8e3c80870adc46d81a08023485c1358e1703da338c11a8e5f1b4a1b6c12e80111a9e4db403d87cd217e010c72b808d011203cc3918e2081131e1c85f80890ee9023690b839b073a394c72a909303b6388447b90448113353c0348109183a23dc0ed8e54808742fc1cf80f500021dd2008ce17046a397c72e8565002210f42198e5b1caa2274775888112164012008c0431cba485c4168e3d19c6369411a8e5f0aca1b6c73080dd01121bd4373802c801f1b6c0018105001e009c90b826b04ba09fc008402799aa08bc6f64011802208d403c85c10ae2485c013808d1a5a))) (q (q (ReplayFast.packedGroup 6 0x3962088cda51cc2235440b887b046a397c48d86810dea38f2086c5b3002d01be3328331257a19349ea8d2f05620e4c1a491fd01e61174037402fa4be029a003c007005d009e0038026802f001c00b407f800e01fa083c00707010406003879881ff001c0d940c5800e031205fc007017d03d600384de81e3001c3ea40e3800e29ea070c00717c5035e06b8cea819b033449040d78dea0346297854b05d502f605e80e2818f10dc26840c38572404a016c4d705c219f401640b98e921b4427186ff117a22dc45381bb0c6a1b02059cd93273e1c9c36340ab864239e203dc1c900f500b601686ea814f001c34a40798e7a07d2037c0d70e89019611a81710062019415b805105de033c1f083cb0296009408291b9029101960288007051e0f6c34a925f006216a418a891b01890176864886e80ab0efcaa140238156074c01180fe80a70f14467405180120f7c48d83e5020a014411a814b000e01fc20c8ed9076620443b692ab1cc23694729805500a6121c8218e0880ab0f940828051027e08d40a5800700fe106476c83b310221db47308da51cb2394c0298e090e06395c240806f1cc1014e1f281050efa452c71082f309d901461f383e5020a2c84003807f08324aac1f2810500a23b64590800700fe10647308da51cb20b5c35d80ef01ea428470e8e570ca6161a028c00700fe10641f28d06808f397427c8e2c805f09cc34a401b803604fc195933d00621282011c1cf006d006e99e82e70d121a2c00d80070b9203a4489853508fa03c200dc051008e0b9c344868b046a06bc05980a704aa00bc7f2810d0036008c02e83cf07a22394848806519020cf42ec40239fca034425286dd0e7a008c2ec88e501864242017c051008e1a24063951900a202cc02381af0d12063427d88e50906006c0178495083e09d40708106805f01440678051008e0b9c344868b000e08d448981af04aa00bc06395190a6a3fec490813f0e0e1c3434a827501aa268c05c402f807e043402a805311ca008a012c101005e0092028c047065603a4041803100a2256c90b405180a2011c3458689000e095434a82e501d212d48ca94fd248501467fd8047800e014434a804701d2020c018832d0ee20622028c27d0662011c0748031096a404c27a83f2808f08d402880b3014e011c13e833103aa4844107827100f1011e00380ad0d29009e0238026804300840e0410d80420662048c02101210426023823e820f011c10240ff808e076207bc04704b103ce023939a81db00840f840eb808e0ef2028c04700a1039e01089a081cb011c1d240e18042067206ec0210ff903460108732819b011c14b40c5808e518a061c0210ab902fe02382f880db011c03640b980422342058c047041902be01089ee8157011c1d140a180420e5a04ec04702fd021e02389f28107011c96c4079804209a2032c02104cd018e01082648097011c5044029804200a2022c047143501060238a3c807b011c5114039808e28d201bc04713f100d60238a288067336400480331a2200e467640339d4203da016c62b07ed009e135828305120ca41c8839304ee167c0324019a4361a4486d8252800f00b40038019007a369412a8026805b001c00c8037007a00041d4804b1236106495540078066095401b8001046a00b40038def07f63f42003c001006e246c12a802d0f3e1ee44418ed90c6611cc003804107f63742003c281006e00d40038fcb017e3ecc4778283010e10dc78a8836805b00dc0008ed9046a18cc016403d800e00240b88001123600f43cf87bd217e01140868df0808b000448d803d0f3e1ef485f817100c60114a548dd080c7000411a891b007a1e7c3de90bf02e252a46f740458002246c01e8ed9008318cc020403d846a00f448d8007008a398472f8e3d0dea2c62019c001000e08d404480090066398472f8e3d0d0a369201ec00700120adc0b88001075208d40a5803d04aa3b64319802d2372000201ec00100661d046d24035806a000201bc009000d00d60318037007a00d411a86331ba237bc37c8ec480c700dc01a800725560b6448d82d300623caa01bc03509ae08d43198e5f12163b647624035846a00042138e5f046a00042138f75000e00247e882db2371009e0038019046a0f941438e17004e106422c80a4804f08d472f8105007618cc74c4007804e39747b9800705b237b2003c079046a096c0138fcd1dee170472e80210c66000401e879f1d36039c3de841900c6109c37790bf010e3f1c6b387631bda143c0b8818b031a001c3f88435072d001e01382351f9a000403c8ef70c66397401e8e9b084e3f1c12d84190b82039c377800700c6021c6b387630a1e06340c58281006e485c4868035117101e60138e5d04aa01e2037c77b1c4100de070806f0dea0312013c281010616a40138001075200440838c32804f020c01b85a9004d020e2d480370002088c11683a90106028416c809c81433aa40838f2a813b00048dc80368107000401b85a90e620a6a03cc033000100de03c80890b5200646718037046a000c71e8da502ee00043f986852a0208a4730881b1c12073430a81a91cae03340d040799b4a000403c8ce3006e095470b85c1046a0a1c010863307523b6463a841904620b242108171031a062c40d87f10f42253c4d04079800216a46d280670db600dc12a8e170b82) (ReplayFast.packedGroup 6 0x3740538271000241cc1e98c328073106404580b7006a019c0148913004204e403180090022025415b807f001a029c03e827100b2206447a8875009608f401180f510161e4c06f803880ff09f401a8029065a4a9c03ec063001201ae83982d91865018e48d8063016e106401a80670052244c01080ef0272095411a8095000a4aac197819b02ca0bbc006892100b202ec028806b02a21d1c3aa87590eb644e4070406b863208946e88d69033e02c2031c0350052244c01080ef026601c411a803f010201fc0b880ad01ba0c64053891b04e20504619405b96ea3e82025c04b086e0cfa01ac05b045a0c54031800d006a0c9c5cd831b04aa02047b9808f015200840b282a10d522c9a031c063015a0202031c1df00220c5401f80a900c6051202dc315001200bc00682f1173501661fc80d8805f00441a6802e809710f41f4402f83be41bc05180211c3600ba024c32f0009011e06b9448808b09cc488403d9bae322a017c02f00d100d618a81d50092004487d82d0801b00345c08b85007a005c2d9803500d60114539804b170e13a48e58047265e21940158b7710a2118c8b983f523022dfa025c0170b66003411a804b094e12a45be8127014a2ddc060932f2102135c1dd892c809707442d9948b016612447c58865064a2cac5bb802b10a2001403e805908c62d3c8a9804a808b01ac2d981d503a21d5c05b83d5224e2e1c5a780450a4e4cbc43291c916ee2144015846322e6012e1fa925916fd011626b84db241a2dfa01ac00d083200d4202897709ce14d453940358832005c2d99151011a005c2d99151265e074411a8045263a00d4338810716ee09845be4045802e3fb40338315008a129c0a34049862a0eb2022c5b30d7e0c543388068806b16cc9708727022500bea36808e802b53ec053400fa14a3bba006c017007a00540358045269608ec01a8073047a29cc11a897f12f62df45bf8b850002029c01781c90d3a003c1d584630776206c1fa84372302022442a8857012e0264422879100b6003408c846b0925011625b803d16ee0054035800107524d7401a8049077601142d485b307e6019c8a781c914f9012630882350e960fac1f480670b523fbc042889507ea1e4c3108444808b18449a3907d1fdd00d690e8b86802b487400a8419009100565c2801703c212dc039921d046a00d489c91830e5e029c00080d508c60ea4a64840d099600540e280ff0806048468780890042088421580b8806b1d442d980a714e600d42ef84eb0c7a223443e952b26c201140258b4c806b00d40258b7a817308d469540a5878a00ba050c7d9014d024e1c98210811f0ba415d800480f70bbc002406996420bc4002405989ee08d491b8058809701ec3ca8c72800b01a4002920315f5001658b8017000a012c0e78069243a023c58e823b121e2c32047c0050eaa023c02581cf01264f241574093812601ac8bd880b100201a425b9139047a1cb42788b11098242bc5874093811e012c03491bb0126294c11d8a4e8127012c0e7890e800b005c34e808f0096073c1b9838300d248745cd88df1016200c0498a5103d646ec0358235227208f439784d709e211948358b1101720254125800507ea031406d8444812701a490e8b18811f01cc034c04b00d2029c00b8093162e023c8ce832d0fa22b92047c08f1631024e034802a811f01a401580ad002e184c04788950ed22c5a047cb1320a6472c528406984fa2bec0348b1303a22c5c04780171626135c3ab82350e3619c4157408f962e005c57d8069162607443ab85b31736069c1578781263a1bcc58e9487161901a600b8b13226e21c4406827d15f62e6c46f405b80d202f202cc401118618a427b8c8302ce10a462e405788564aaa02ac3c52a59011e30981e6808300a4411804100220df424b4041805200442d7802905aa125a014c001005238b201dc03b0ade10fa00ec0170b6601045a38a9b03923f52008c235027e00741f183e7026a04ec02b80211c9e011c082893500aa004202bc0a909fd015607790fd056e0aec3b8805b01f5011e09d8135046a04fc00e841907c60f9c0238445011e00840778567020a2c8487e8010808f2c8408292ab0005007609f83dd008e029c92f8235003a0f8c1f3806b0a0612c449b4047a33a08d41f1801d096e02b42878092803b04fc1f1810500060074014cdcb0e623caa00ec00307c612ac082400380060f740238da5003a397402a810d1cb9000e6d280570832396405283d9020a203c40a888300b2014472e80a10d7a38b411a80031cbe00fc489802901de43f42ee8e3d06d609541718e16814b014402783e880af01440238057267a0fa202bce5900a239746d280a10d7a38b40748235000601641ec810502e2162407340559ca6162c02785a9014239640828ed90daa00fc04a813f1c5a24d409a805721ea04ec4338029014a206c40987a10ede16d415e8bd30082388402a80bb01f502960828ed90761028602785a9094e08d41f48e5f00b2044472d804f020a3b6421088151106205c426881b0f42204477585a90daa00fc257848701423954052833f1c12089c71689131c7a00a4077810b203a3fda050c0c70f660282088c04f020a3b64210881b0f42044405080ef021605ec71e4111809e041472a841b09ae01ac11a8440808f00040888e6100a2397435b8047027e)) (q (ReplayFast.packedGroup 6 0x3c411a800d062a00148ca90cb00f6005c00381c703c203d4403880b0f82414c00080150012298c0368c410e36135c89b40018b5207f4000400780be00543434003800e002c01780028017000c0c2800703be43b4a37800b19b1001e11a8006800708d4001400b84ba22e2002c32b0009000600082328007029c00380030022003c00683ad21da002400991fd064e2d82001c0070712003c05380ab000a0afc00c80410012006c12a80130322001c0078003014e006400d8255015600141fe83890012004c868800b0082023c332807100ea22b403c83e91dca16949a981931cfa3202009c0ab000a0034009958514b60da4366401b8156001407287d9049200840ad8b2a8033000c1f940138e720032001c0011c7a001c1c4800f057e004c1ec8041011e160c33280030002029c3ec871914b6043c11389c68027001c0a3400f800238b4003c00f000e004400d80d2801f00040038003000e003c15b8013004a096c00e921b0f361904010832d0726004413e80f701da1b8449080cd003218fc08180551221007600080070026003c19682b704b6019c9d5803b005602fc00e810e804b004c12d80070c820f6400782b7002204cc01080250b06024490d936518ee03da009c0070036001c0998139014e0424010800f04b609b412380fb0cbe00340198008800f003c15b800712361a4407581a0800f001c009800f094e0c5425a84b7004a19c4011800d01ea202c004905306ca061c01b8aa7281e2a82012c91b001d001e1c88013001e0adc003832d004a009c092866500de0872013c001289200f405a80d104520b746cd4013804e0e4c1c88007001e0adc8ca832d01fa004c69780248027465400782190026032c02391390a3d009e0068007001e0adc18a8331059a4654865802301ea202c8298009002a0d641b280c301c64f5c5338087083a2992012c0012892197c08d82c300510056053824706aa1cdc00a4007801e0adc0128027000e00d49d58393027a1a44383832d11fa12d40224007856e001c19882fd060a4eac20f8690804b003c15b8027004a00d49d584b5005900d603b827104e6024a016c32d072211e43cd87710f92017419e87e502dd0096000800f056e0cc417e80a704d6003402780252756197c37286910dde441c0198a471c8a385421393e8804f0d8c013800f056e4cdc15b93ab005a0fca019c35906ca0402016c09d09ea1972013c3630141003e007813f004d00a666682291b35009e90b800506563f8402783ec801f0014197800f014e013c727802704aa091c01480610012367c00b40298002393408787411b55009e000800304b5006e0008002801f013c1f940099c7a000611a8039001e006c00280090086000490b401b801e00140048043007e003c002802704b600cc00480350052554417780050036013c18a80ad065604dc039800d014e001c7f08271113223940168adf046e0322016c4a716b200b498f4029801e0014013825b0066020c014801b0656058a01fc04f001e0014004803f0086342201fc001019e013c0078005007e00cc04180010656408201fc04f001e001412d8027009a000467588eb00ae3582014c03f0009003e0048c11001e00c401440338012023c0258033009b00c401f404b883200cc15b92ab009e3584000832b128d010e01882ee807f00241774033800a002401f8033000900fe01893aa8073002404740338012265c117800e805308bc4cb400f8012000468a82d90582333a004c04f001e00240218004801f0adc04d40098066003c004827d266e00a201ac001036900a601480338002003c15b91b91ac2424c1f6401f84061832007c0010399002600780a700ee007c0028001006600246eb85951ba20fec3fc4033801e029c03b801f005301ac002401f801e0cbc053400f801e000403480a70ce243b40ef88b90065003e0008183014d000600f80a7006a00340278001005208d4116832100a246e412e800f0c4d00d611a800104b600e415b801f014e0004027846f046a09ac01f82ef0012393c8dc8d851c0635a401a8d4d00b61ef40a0855f295500fe320801f014e09b409c80fb004100e600f80a7027200e403a807106624cdc180803f04da1904057403f8002039201dc26d055a248201cc0051236002400f80a7046a00043ec8958803f012c00f82d30051007e01c801f00a23dca00fc011009e077c025832d0726016401c81f703f20adc11a800105b2375c004899705da36e41c68df71bf6318432690470cca4af469783b1003e37cc19988110f8e1db46df870304da0d246f180cd08ba014a01cc001009e08d4025801103be0cb41c980590b5209f412d8641004203bc031813300e201d415b803b05b20b0401c85db049a4af4079863f069201543a285a107d100ee02581f7009e16a40ef832d0726016417681f90762206c0008235002209f412d8641004203bc031823900560de41118133062a01c403a82b71f020804756803f1ba200ec163817502e63a2c2ed824d257a02ec079863f0692098c02a87450fa61f5c2d086990fda06ac1d38a5705ee013408f40639bae37747c0820117da374202cc2b7115a4a9c87182710ee2004a007c26b1f42003c6c0404b800a0cbc017403f9f0210ac10040399232265a01ac09f1b6500060318009006a00a401f8071026600e40408171015a) (q (ReplayFast.packedGroup 1 0x6000800301f201a2000c0050092000c028800300ca0004002c0030062246a000c00d062a000425b802301ea12dc2538315003e005a000c0030062) (ReplayFast.packedGroup 0 0x80510005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30335 : (runProg 6 (evenMask 217) (s30335,get4 s30335 0) p30335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h74 h76 h82 h84 h86 h88 h94 h100 h104 h106 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z923 20),(R Z4811 u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨(R u86 Z2794 86),(R Z7175 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5158 u42 42) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z6544 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2988 u42 42),Z7303,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5541,Z1371,Z1371⟩,⟨Z2390,(R (R Z6786 u40 40) u104 104),Z2390,Z2390⟩,⟨Z3201,(R (R Z7571 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z693,(R (R Z4528 u42 42) u106 106),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5734 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6998,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z7730 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),Z4850,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1932,(R Z6130 u74 74),Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3849,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1264,Z5179,Z1264,Z1264⟩,⟨Z2238,(R (R Z6635 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u63 Z3031 63),Z7342,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4182 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u20 Z1405 20),Z5583,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2454,(R (R Z6856 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4618,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5800 u42 42) u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z7766,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),(R Z4899 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1971 u104 104),(R Z6222 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7244 u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,(R (R Z5457 u42 42) u106 106),Z1293,Z1293⟩,⟨Z2318,(R Z6714 u82 82),Z2318,Z2318⟩,⟨Z3093,(R (R Z7363 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4410,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1469,(R (R Z5633 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R (R Z6890 u74 74) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R Z7668 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4661 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R Z5838 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7096 u74 74) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R (R Z7824 u40 40) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨(R Z2025 u104 104),(R Z6452 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4002,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1310,Z5510,Z1310,Z1310⟩,⟨Z2357,(R Z6754 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3154 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4478,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,(R (R (R Z5691 u42 42) u106 106) u124 124),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6922,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7697 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4706,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1858 100),Z5865,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2774,(R Z7136 u74 74),Z2774,Z2774⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z4819 u42 42) u106 106),Z934,Z934⟩,⟨Z1906,Z6070,Z1906,Z1906⟩,⟨(R u86 Z2798 86),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5164,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2191,Z6562,Z2191,Z2191⟩,⟨Z2998,Z7320,Z2998,Z2998⟩⟩,⟨⟨(R Z480 u12 12),Z4154,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1382,Z5558,Z1382,Z1382⟩,⟨(R Z2397 u106 106),(R Z6818 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3211,(R Z7584 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z697,Z4539,Z697,Z697⟩,⟨(R Z1628 u24 24),Z5747,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),Z7014,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7744,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z4858,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1942,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1942,Z1942⟩,⟨(R u127 Z2847 127),(R (R Z7227 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z283 86),Z3861,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1273,Z5189,Z1273,Z1273⟩,⟨Z2248,(R (R Z6641 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4342 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,Z5599,Z1421,Z1421⟩,⟨(R Z2479 u40 40),(R (R Z6866 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3247 63),(R Z7633 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4628,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨Z2647,(R (R Z7049 u74 74) u82 82),Z2647,Z2647⟩,⟨Z3455,(R (R Z7781 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),Z5103,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1975,Z6310,Z1975,Z1975⟩,⟨(R u88 Z2892 88),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,Z5463,Z1297,Z1297⟩,⟨Z2329,Z6727,Z2329,Z2329⟩,⟨Z3097,(R (R Z7379 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z616 76),Z4426,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1491,(R (R Z5637 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6901 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4666 u42 42) u106 106) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1798 100),(R (R Z5842 u42 42) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),(R Z7106 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,(R (R Z7828 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3760,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1154 u24 24),Z5135,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z7287 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4024 u42 42) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5520,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2364,(R Z6761 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z7442 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4490,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z5717,Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6931,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u124 124),(R Z7708 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4718,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5964 u82 82),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2778 u22 22),(R (R (R Z7153 u40 40) u74 74) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z4825,Z961,Z961⟩,⟨Z1919,Z6086,Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R Z7187 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,Z5168,Z1247,Z1247⟩,⟨Z2211,(R (R Z6576 u40 40) u104 104),Z2211,Z2211⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7325 u40 40) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z484 u42 42),Z4166,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1392,(R (R Z5567 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6828,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z7595,Z3220,Z3220⟩⟩,⟨⟨(R Z719 u74 74),Z4550,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u88 Z1649 88),(R (R Z5789 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z7750 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),(R Z4874 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1956,(R Z6186 u82 82),Z1956,Z1956⟩,⟨Z2855,(R Z7234 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z289 86),Z3866,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1285,Z5422,Z1285,Z1285⟩,⟨(R u100 Z2273 100),(R (R Z6646 u40 40) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3068 u124 124),(R Z7350 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5606 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2503,Z6874,Z2503,Z2503⟩,⟨(R u127 Z3251 127),(R Z7640 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4638,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5813,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u20 Z2662 20),(R (R Z7057 u74 74) u94 94),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3464,(R (R Z7801 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z113,Z3733,Z113,Z113⟩,⟨(R u86 Z1059 86),(R (R Z5108 u42 42) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1999 u40 40),Z6338,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2906 u104 104),(R Z7256 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3931,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,Z5484,Z1301,Z1301⟩,⟨Z2344,(R (R Z6737 u74 74) u94 94),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7388,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4446,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),Z5659,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z6911 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7687,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1811,(R (R Z5847 u42 42) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7832 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3764,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1161 88),Z5140,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R Z7292 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4034,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5528,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2376,(R Z6768 u94 94),Z2376,Z2376⟩,⟨Z3182,Z7451,Z3182,Z3182⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨(R Z1526 u22 22),Z5722,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2548 49),(R (R Z6975 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4754,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5990,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u86 Z2783 86),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z4836 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R Z6102 u74 74) u82 82),Z1924,Z1924⟩,⟨(R u63 Z2823 63),(R Z7199 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z258,Z3841,Z258,Z258⟩,⟨Z1257,(R (R Z5175 u42 42) u106 106),Z1257,Z1257⟩,⟨Z2223,Z6618,Z2223,Z2223⟩,⟨Z3018,Z7331,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4175,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1398,(R (R Z5571 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6835 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u94 94),(R (R Z7613 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4606,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5796 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z7035,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,Z7757,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4885 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1960,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1960,Z1960⟩,⟨(R Z2880 u40 40),(R (R Z7239 u82 82) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z295,Z3874,Z295,Z295⟩,⟨Z1289,Z5430,Z1289,Z1289⟩,⟨Z2295,(R (R Z6652 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3086,Z7358,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z608 76),Z4386,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1455,Z5621,Z1455,Z1455⟩,⟨(R u49 Z2510 49),Z6881,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z7649,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4654 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1763 u106 106),(R (R Z5819 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 Z2685 100),(R Z7065 u74 74),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3491,(R (R Z7818 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5114,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2015,(R (R Z6423 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3978,Z353,Z353⟩,⟨Z1305,(R (R Z5491 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2350,(R Z6748 u82 82),Z2350,Z2350⟩,⟨Z3149,Z7394,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z632 15),Z4458,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1501,Z5676,Z1501,Z1501⟩,⟨(R u113 Z2535 113),(R Z6916 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z7693 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4694,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1848 100),(R (R Z5851 u42 42) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2750,(R (R Z7127 u74 74) u94 94),Z2750,Z2750⟩,Z3543⟩⟩,⟨⟨⟨Z194,Z3773,Z194,Z194⟩,⟨Z1168,Z5144,Z1168,Z1168⟩,⟨Z2125,Z6538,Z2125,Z2125⟩,⟨Z2978,Z7297,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5534,Z1364,Z1364⟩,⟨Z2383,Z6776,Z2383,Z2383⟩,⟨Z3197,(R (R Z7472 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z689,Z4522,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5730 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6989 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z7724 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z879 20),Z4764,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1892,Z6008,Z1892,Z1892⟩,⟨Z2790,(R Z7166 u74 74),Z2790,Z2790⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z924 20),Z4814,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1900,Z6054,Z1900,Z1900⟩,⟨(R u86 Z2795 86),(R (R Z7177 u82 82) u94 94),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5159,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2134 u106 106),Z6546,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2989 u42 42),Z7304,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5552 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2394,(R (R Z6811 u40 40) u104 104),Z2394,Z2394⟩,⟨Z3203,Z7577,Z3203,Z3203⟩⟩,⟨⟨Z694,Z4530,Z694,Z694⟩,⟨Z1606,(R (R Z5735 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z6999,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7731 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),(R (R Z4852 u42 42) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1933,(R Z6138 u74 74),Z1933,Z1933⟩,⟨(R u127 Z2840 127),(R Z7223 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3854,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1265,Z5183,Z1265,Z1265⟩,⟨Z2240,(R (R Z6636 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u63 Z3036 63),(R Z7343 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4186,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1407,Z5585,Z1407,Z1407⟩,⟨(R Z2475 u40 40),(R (R Z6863 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3234 63),Z7626,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4620,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5801 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3430,Z7767,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),Z5094,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1972 u104 104),Z6243,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7245 u82 82) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3880,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,Z5459,Z1294,Z1294⟩,⟨Z2319,Z6715,Z2319,Z2319⟩,⟨Z3094,(R (R Z7370 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4411,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1470,(R (R Z5634 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6891 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4662 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),(R (R Z5839 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3512,(R (R Z7825 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R (R Z5131 u42 42) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),Z6454,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7283 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4006,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1311,Z5512,Z1311,Z1311⟩,⟨Z2358,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z7434 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4482,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5692 u42 42) u106 106),Z1510,Z1510⟩,⟨Z2541,(R (R Z6925 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z7702 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1859 100),(R Z5869 u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2775 u22 22),(R Z7142 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z4820,Z935,Z935⟩,⟨Z1911,(R (R Z6075 u40 40) u104 104),Z1911,Z1911⟩,⟨(R u86 Z2799 86),(R Z7183 u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z5165 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨Z3009,(R Z7321 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4158,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1388,(R (R Z5559 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2398,(R (R Z6822 u40 40) u104 104),Z2398,Z2398⟩,⟨Z3214,(R Z7585 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z706,Z4542,Z706,Z706⟩,⟨Z1629,(R Z5748 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z7746,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z984 20),(R (R Z4869 u42 42) u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1943,(R Z6162 u74 74),Z1943,Z1943⟩,⟨(R u127 Z2849 127),(R Z7228 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3862,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1274,(R Z5192 u124 124),Z1274,Z1274⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6642 u40 40) u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3061 127),(R Z7347 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4343 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1423 76),(R (R Z5601 u42 42) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2493,(R (R Z6867 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u127 Z3248 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4630,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5810,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u20 Z2654 20),(R (R Z7050 u74 74) u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3456,(R (R Z7798 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z5104,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1976 u104 104),Z6312,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u88 Z2898 88),(R Z7253 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,(R (R Z5474 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2330,Z6728,Z2330,Z2330⟩,⟨Z3124,(R (R Z7380 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4434,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1492,(R Z5652 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),Z7682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1799 100),(R (R Z5843 u42 42) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3522,(R (R Z7829 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3761,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1156 88),(R Z5136 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2096,Z6482,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z7289 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4028,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5521,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2368,(R Z6762 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3166 127),Z7445,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4494,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R (R Z5718 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2545 49),(R Z6935 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z7710 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5978,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2779 u22 22),(R (R (R Z7154 u40 40) u74 74) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4829,Z962,Z962⟩,⟨Z1920,Z6094,Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R Z7190 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1248,(R (R Z5172 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2215,Z6590,Z2215,Z2215⟩,⟨(R (R Z3015 u106 106) u124 124),Z7328,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4168,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1393,(R (R Z5568 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6829 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R (R Z7598 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4594 u42 42) u106 106),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u88 Z1650 88),Z5790,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2619,(R (R Z7021 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3397,(R (R Z7751 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4876 u42 42) u106 106),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1957,(R (R Z6190 u82 82) u94 94),Z1957,Z1957⟩,⟨Z2859,(R Z7235 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z290 86),Z3868,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1286,(R (R Z5424 u42 42) u106 106),Z1286,Z1286⟩,⟨(R u76 Z2275 76),(R (R Z6647 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3074,(R Z7351 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u76 Z599 76),Z4370,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨(R Z2504 u104 104),Z6875,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),(R Z7641 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4642 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u42 42),(R Z5814 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u20 Z2665 20),(R Z7058 u74 74),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R (R Z7802 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,Z5109,Z1075,Z1075⟩,⟨(R Z2001 u40 40),Z6402,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3939,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R Z5488 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2345,(R Z6738 u74 74),Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z7389,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),Z5660,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6912 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z7689 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4678,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R (R (R Z5848 u42 42) u106 106) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z7123 u74 74) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,Z7850,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3765,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1162 88),(R (R Z5141 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,Z7294,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5529,Z1341,Z1341⟩,⟨Z2377,(R (R Z6772 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3194,Z7467,Z3194,Z3194⟩⟩,⟨⟨Z676,(R Z4506 u124 124),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5723 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6982 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4756,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6002 u40 40) u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2787,(R Z7160 u74 74),Z2787,Z2787⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z4838,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1929,(R Z6110 u74 74),Z1929,Z1929⟩,⟨(R u63 Z2824 63),(R Z7215 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z262,Z3842,Z262,Z262⟩,⟨Z1259,(R (R (R Z5176 u42 42) u106 106) u124 124),Z1259,Z1259⟩,⟨Z2229,Z6622,Z2229,Z2229⟩,⟨(R u63 Z3019 63),(R Z7332 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4176,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u20 Z1399 20),Z5574,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u94 94),(R (R Z7614 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4608,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5797 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7037 u74 74) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,Z7759,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,(R (R Z4886 u42 42) u106 106),Z1037,Z1037⟩,⟨Z1967,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1967,Z1967⟩,⟨(R Z2881 u24 24),(R (R Z7240 u82 82) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1290,(R (R Z5436 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2300,Z6666,Z2300,Z2300⟩,⟨Z3087,Z7359,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4396 u42 42) u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1456,Z5622,Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6882,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z7650,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4656 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5820 u42 42) u106 106),Z1765,Z1765⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7066 u74 74),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3493,(R (R Z7819 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5116,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2016,(R (R Z6424 u40 40) u104 104),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3994,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1306,(R (R (R Z5492 u42 42) u106 106) u124 124),Z1306,Z1306⟩,⟨Z2351,(R Z6751 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z7395,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4462 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5687 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6917,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R Z7694 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4696,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1852 100),(R (R (R Z5852 u42 42) u106 106) u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2753,(R (R (R Z7130 u40 40) u74 74) u104 104),Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨Z2128,Z6540,Z2128,Z2128⟩,⟨Z2980,Z7299,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5535 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2384,Z6777,Z2384,Z2384⟩,⟨Z3198,(R (R Z7473 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z690,(R (R Z4525 u42 42) u106 106),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6993,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3335,(R Z7726 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R Z889 u22 22),Z4767,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨Z2791,(R Z7170 u74 74),Z2791,Z2791⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z925 20),Z4815,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1901,Z6062,Z1901,Z1901⟩,⟨Z2796,(R Z7178 u82 82),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5160,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,Z6554,Z2135,Z2135⟩,⟨(R Z2990 u42 42),Z7305,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1376,Z5555,Z1376,Z1376⟩,⟨(R Z2395 u106 106),Z6812,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3208,(R Z7580 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z695,Z4534,Z695,Z695⟩,⟨Z1622,(R (R (R Z5736 u42 42) u106 106) u124 124),Z1622,Z1622⟩,⟨(R Z2593 u82 82),(R (R Z7009 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,(R (R Z7734 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z978 20),Z4855,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1934,(R (R (R Z6142 u40 40) u74 74) u104 104),Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R Z7224 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨Z1267,Z5186,Z1267,Z1267⟩,⟨Z2241,(R (R Z6639 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z7344 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4320,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1409 20),Z5587,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2477,(R (R Z6864 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3238 63),Z7629,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4622 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5803,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7768,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3719,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1048 u22 22),(R (R Z5095 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1973 u104 104),(R (R Z6266 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2886,(R (R Z7246 u82 82) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,Z5460,Z1295,Z1295⟩,⟨Z2326,(R Z6720 u94 94),Z2326,Z2326⟩,⟨Z3095,Z7375,Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4418,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1471,(R (R Z5635 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R (R Z7670 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4663 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R (R Z5840 u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),(R Z7102 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3514,(R (R Z7826 u40 40) u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R Z1151 u24 24),Z5132,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),Z6456,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7284 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4014,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1314,(R (R Z5514 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2362,(R Z6759 u82 82),Z2362,Z2362⟩,⟨(R u127 Z3163 127),(R Z7436 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4486 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,Z5704,Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6928,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4712,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1860 100),(R Z5872 u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2776 u22 22),(R (R (R Z7145 u40 40) u74 74) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,Z4822,Z937,Z937⟩,⟨Z1912,(R (R Z6076 u40 40) u104 104),Z1912,Z1912⟩,⟨Z2800,(R Z7184 u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨Z2209,Z6566,Z2209,Z2209⟩,⟨(R (R Z3012 u106 106) u124 124),Z7322,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4162 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1389,Z5565,Z1389,Z1389⟩,⟨(R Z2399 u106 106),Z6825,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3215,(R Z7587 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4543,Z712,Z712⟩,⟨(R Z1630 u24 24),Z5749,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R (R Z7748 u40 40) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z985 20),Z4870,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1944,(R Z6166 u74 74),Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3863,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1282,Z5419,Z1282,Z1282⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z6643 u40 40) u104 104),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3062 127),(R Z7348 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4344 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1426 76),Z5603,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2501 u104 104),(R (R Z6868 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3249 127),(R Z7638 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4634,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5811,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u20 Z2656 20),(R (R Z7052 u74 74) u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3458,(R (R Z7799 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1057 86),Z5106,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1977,(R (R Z6322 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u88 Z2900 88),(R Z7254 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1299,Z5477,Z1299,Z1299⟩,⟨Z2342,(R (R Z6731 u74 74) u82 82),Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R (R Z4442 u42 42) u106 106),Z618,Z618⟩,⟨Z1493,Z5655,Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z6907 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7683,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4670 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1800 100),(R (R Z5844 u42 42) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R (R Z7118 u74 74) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R (R Z7830 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3762,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1158 88),Z5137,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),(R Z6494 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),(R Z7290 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4030,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5523,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2369 u42 42),(R Z6763 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3175,(R (R Z7446 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1521 u22 22),Z5719,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6960 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7711 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5986 u94 94),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2781,(R (R (R Z7155 u40 40) u74 74) u104 104),Z2781,Z2781⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z4831 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,Z6096,Z1922,Z1922⟩,⟨(R u63 Z2820 63),(R (R Z7191 u82 82) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1254,(R (R Z5173 u42 42) u106 106),Z1254,Z1254⟩,⟨Z2218,(R (R Z6603 u40 40) u104 104),Z2218,Z2218⟩,⟨(R Z3016 u106 106),Z7329,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z512,Z4170,Z512,Z512⟩,⟨Z1394,(R (R Z5569 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u94 94),(R (R Z7605 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4596 u42 42) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1655 u94 94),Z5792,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2621 113),Z7027,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R (R Z7752 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4883 u42 42) u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1958,(R Z6194 u82 82),Z1958,Z1958⟩,⟨Z2860,(R Z7237 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z292 86),Z3871,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1287,Z5425,Z1287,Z1287⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6648 u40 40) u104 104),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3083,(R Z7352 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z600 76),Z4374,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1452,Z5617,Z1452,Z1452⟩,⟨(R Z2505 u104 104),Z6878,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3253 127),(R Z7642 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4646,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1750 100),(R (R Z5817 u42 42) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2668 u36 36),(R (R (R Z7061 u40 40) u74 74) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3488,Z7813,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5111,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2002 u40 40),Z6410,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3946 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R (R Z5489 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2347,(R (R (R Z6741 u40 40) u74 74) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3137 63),Z7392,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5661 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),(R Z6913 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4680,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1846 100),(R (R Z5849 u42 42) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2744 113),(R (R Z7124 u74 74) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z7852,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3769,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1165 88),Z5142,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,(R Z6510 u94 94),Z2121,Z2121⟩,⟨Z2969,Z7295,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z415 1),(R Z4042 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,Z5531,Z1362,Z1362⟩,⟨Z2378,Z6774,Z2378,Z2378⟩,⟨Z3195,(R (R Z7470 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z682,Z4510,Z682,Z682⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5724,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4757,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z6003 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u86 Z2788 86),(R Z7163 u74 74),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z4842 u42 42) u106 106),Z969,Z969⟩,⟨Z1930,(R Z6118 u74 74),Z1930,Z1930⟩,⟨(R u63 Z2826 63),(R (R Z7216 u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3847,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,(R (R Z5177 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2236,(R (R Z6631 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z7333,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,Z5576,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6838 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u94 94),(R (R Z7615 u40 40) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4610,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5798 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7038 u74 74) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z7763,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3699,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R (R (R Z4887 u42 42) u106 106) u124 124),Z1038,Z1038⟩,⟨Z1968,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1968,Z1968⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3876,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1291,Z5443,Z1291,Z1291⟩,⟨Z2303,Z6670,Z2303,Z2303⟩,⟨Z3091,Z7360,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z610 76),Z4406,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1464,(R Z5623 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R (R Z6884 u74 74) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4658 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5821 u42 42) u106 106) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R (R Z7075 u40 40) u74 74) u104 104),Z2700,Z2700⟩,⟨Z3495,(R (R Z7820 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5120 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2022,Z6438,Z2022,Z2022⟩,⟨Z2935,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R Z375 u40 40),Z3998,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1307,(R (R Z5493 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2352,(R Z6752 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z7396,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5689 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6919,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z7695 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4698,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1853 100),Z5853,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2761,(R Z7134 u74 74),Z2761,Z2761⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3792,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5146 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6542 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2983,(R (R Z7300 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5538,Z1369,Z1369⟩,⟨Z2388,Z6778,Z2388,Z2388⟩,⟨Z3199,Z7487,Z3199,Z3199⟩⟩,⟨⟨Z691,(R (R Z4526 u42 42) u106 106),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5732 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3341,(R Z7727 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z917,(R (R Z4806 u42 42) u106 106),Z917,Z917⟩,⟨Z1894,(R Z6030 u74 74),Z1894,Z1894⟩,⟨(R u86 Z2792 86),(R Z7171 u74 74),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z926 20),Z4817,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1905,Z6064,Z1905,Z1905⟩,⟨(R u86 Z2797 86),(R Z7180 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5161,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨(R Z2991 u42 42),Z7306,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,⟨Z1381,Z5556,Z1381,Z1381⟩,⟨(R Z2396 u106 106),Z6817,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3209,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z696,Z4538,Z696,Z696⟩,⟨(R Z1627 u24 24),(R (R Z5737 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,⟨Z3378,(R (R Z7741 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z979 20),(R Z4857 u124 124),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1941,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1941,Z1941⟩,⟨(R u127 Z2846 127),(R Z7226 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3860,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1268,(R Z5188 u124 124),Z1268,Z1268⟩,⟨Z2242,(R (R Z6640 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R Z7345 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4341 u42 42) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u20 Z1412 20),(R Z5596 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),(R (R Z6865 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),Z7631,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4624 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5804,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R (R Z7048 u74 74) u82 82),Z2645,Z2645⟩,⟨Z3452,(R (R Z7779 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u86 Z1051 86),Z5102,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1974 u104 104),(R (R Z6268 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z7247 u82 82) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R Z5462 u124 124),Z1296,Z1296⟩,⟨Z2328,(R (R Z6724 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3096,(R (R Z7378 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4422,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1490,(R (R (R Z5636 u42 42) u106 106) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R Z6898 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7671 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z758,(R (R Z4664 u42 42) u106 106),Z758,Z758⟩,⟨(R u100 Z1797 100),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),(R Z7104 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R (R Z7827 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R Z1153 u24 24),Z5134,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R (R Z6466 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7286 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4018,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1318,Z5515,Z1318,Z1318⟩,⟨Z2363,(R Z6760 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3164 127),(R Z7441 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4488 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,(R Z5707 u124 124),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6929,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R Z7706 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z811,(R Z4716 u124 124),Z811,Z811⟩,⟨(R u100 Z1864 100),(R Z5958 u74 74),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2777 u22 22),(R (R (R Z7152 u40 40) u74 74) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z4823,Z960,Z960⟩,⟨Z1918,Z6078,Z1918,Z1918⟩,⟨Z2806,(R Z7186 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3828,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1238,Z5167,Z1238,Z1238⟩,⟨Z2210,(R (R Z6575 u40 40) u104 104),Z2210,Z2210⟩,⟨(R Z3013 u124 124),Z7324,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4164 u42 42) u106 106),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1390,(R (R Z5566 u42 42) u106 106),Z1390,Z1390⟩,⟨(R Z2400 u106 106),Z6826,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3217,(R (R Z7590 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4546 u124 124),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1631 u24 24),(R Z5752 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2606 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3394,(R (R Z7749 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z986 20),Z4872,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,(R Z6182 u82 82),Z1955,Z1955⟩,⟨(R u127 Z2852 127),(R Z7233 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨Z1283,Z5420,Z1283,Z1283⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z6644 u40 40) u104 104),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3063 127),(R Z7349 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4348,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1432 76),Z5604,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2502 u104 104),Z6873,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3250 127),(R Z7639 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4636,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1735 u36 36),(R Z5812 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u20 Z2660 20),(R Z7055 u74 74),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3460,(R (R Z7800 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),Z5107,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1989,(R (R Z6323 u40 40) u104 104),Z1989,Z1989⟩,⟨(R u88 Z2903 88),(R Z7255 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3927,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R (R Z5481 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2343,(R Z6735 u74 74),Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4444 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R (R Z5656 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z7684,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4672 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R Z5846 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R (R Z7120 u74 74) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R (R Z7831 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1159 88),Z5139,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2958 113),(R Z7291 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5525 u42 42) u106 106),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R Z2370 u42 42),Z6767,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3177,Z7450,Z3177,Z3177⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨(R Z1525 u22 22),Z5721,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2547 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4730 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1868 100),(R Z5988 u94 94),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2782,(R (R (R Z7156 u40 40) u74 74) u104 104),Z2782,Z2782⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),Z4834,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,Z6098,Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z249,Z3832,Z249,Z249⟩,⟨Z1256,(R (R Z5174 u42 42) u106 106),Z1256,Z1256⟩,⟨Z2219,(R (R Z6604 u40 40) u104 104),Z2219,Z2219⟩,⟨(R (R Z3017 u106 106) u124 124),Z7330,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1396 20),(R (R (R Z5570 u42 42) u106 106) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6834 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),(R (R Z7612 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4598,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1659,(R Z5794 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z7032,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R (R Z7753 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4884 u42 42) u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1959,(R Z6196 u82 82),Z1959,Z1959⟩,⟨Z2870,(R (R Z7238 u82 82) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z293 86),Z3873,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z6651 u40 40) u104 104),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3085,(R (R Z7355 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z601 76),Z4378,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1454,(R (R Z5618 u42 42) u106 106),Z1454,Z1454⟩,⟨(R u49 Z2509 49),Z6880,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4652 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1751 100),(R (R Z5818 u42 42) u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2679 100),(R Z7064 u74 74),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3489,Z7817,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5112,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2003,(R (R Z6422 u40 40) u104 104),Z2003,Z2003⟩,⟨(R u49 Z2920 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3959,Z349,Z349⟩,⟨Z1304,(R (R Z5490 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2348,(R Z6744 u74 74),Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z7393,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z5673 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6914 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7692 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4682,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1847 100),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),(R (R Z7125 u74 74) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3771,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z2122,(R Z6522 u94 94),Z2122,Z2122⟩,⟨Z2976,(R Z7296 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1363,Z5533,Z1363,Z1363⟩,⟨Z2382,Z6775,Z2382,Z2382⟩,⟨Z3196,(R (R Z7471 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z688,Z4518,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5725 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6988 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z4761 u42 42) u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1873,(R (R Z6004 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u86 Z2789 86),(R Z7164 u74 74),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z972 20),Z4848,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1931,(R (R Z6126 u74 74) u94 94),Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z7217 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3848,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1262,Z5178,Z1262,Z1262⟩,⟨Z2237,(R (R Z6632 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4180,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u20 Z1403 20),Z5581,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7616 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4614 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5799 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z7764,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),(R (R Z4888 u42 42) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1969,(R Z6212 u82 82),Z1969,Z1969⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7243 u82 82) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z5446,Z1292,Z1292⟩,⟨Z2316,(R Z6713 u74 74),Z2316,Z2316⟩,⟨Z3092,Z7361,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z611 76),Z4409,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1465,(R (R Z5625 u42 42) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6885 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4660 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),Z5828,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7079 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R Z7823 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5125 u124 124),Z1141,Z1141⟩,⟨(R Z2024 u104 104),(R Z6450 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4000,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1308,Z5509,Z1308,Z1308⟩,⟨Z2356,(R (R Z6753 u82 82) u94 94),Z2356,Z2356⟩,⟨(R u127 Z3153 127),(R Z7423 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R (R Z5690 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2538 113),(R Z6921 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R Z7696 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4700,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1854 100),(R Z5864 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2767,(R Z7135 u74 74),Z2767,Z2767⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5147,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z6543 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,Z7301,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z5539,Z1370,Z1370⟩,⟨Z2389,(R Z6782 u94 94),Z2389,Z2389⟩,⟨Z3200,(R Z7567 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z692,(R (R Z4527 u42 42) u106 106),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5733 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6997,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3345,(R Z7729 u94 94),Z3345,Z3345⟩⟩,⟨⟨(R u20 Z922 20),Z4809,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1896,Z6042,Z1896,Z1896⟩,⟨Z2793,(R Z7173 u82 82),Z2793,Z2793⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30335 ok30335)
