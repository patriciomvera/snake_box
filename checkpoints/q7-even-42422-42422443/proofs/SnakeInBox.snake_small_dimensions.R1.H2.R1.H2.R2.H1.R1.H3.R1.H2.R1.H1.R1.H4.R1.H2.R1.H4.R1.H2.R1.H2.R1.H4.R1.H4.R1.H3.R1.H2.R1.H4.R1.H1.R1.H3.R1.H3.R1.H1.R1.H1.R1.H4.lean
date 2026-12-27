import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 1044938474623041596) (lf 155653)) (node (lf 15503515783) (lf 7526974227183351070744) (lf 15503515783) (lf 15503515783)) (node (lf 1071978770998051014) (lf 105013292728328) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 891820483057057800) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 878301993364799516) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296319124) (lf 8264979100320919928860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398212635) (lf 1098983322371915796) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 9002857861673805905932) (lf 1056879) (lf 1056879))) (node (node (lf 99516339658901) (lf 1135014320695902262) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 112162266251328) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1004413779926663224) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 846777889042399268) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280076) (lf 1117015863829921888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 1008916274136809536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 15839518828) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 846770194608521258) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597579) (lf 13086605328) (lf 1098986069003305028) (lf 1597579)) (node (lf 2885984269) (lf 7379517368183718068248) (lf 2885984269) (lf 2885984269)) (node (lf 1728709) (lf 115461539381256) (lf 1728709) (lf 1728709)) (node (lf 16712130745) (lf 753672) (lf 16712130745) (lf 16712130745))) (node (node (lf 918820095354028164) (lf 1134996726765027356) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 9298059818845317169180) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 12818546724) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 846758097832935444) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 112163272884288) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1008918478797406284) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1062957271447273508) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 900805692213133328) (lf 778255) (lf 778255)) (node (lf 50033081294923) (lf 1117015860944044096) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 76968229961736) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 1062942977796309034) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 123156241842192) (lf 8560235117180634153034) (lf 13221601413)) (node (lf 1466419) (lf 9150485864056349065240) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 891817738975625228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 9395535884) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 138549404860462) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 109963242962990) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827035) (lf 801734198536060970) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 107762072190996) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893333) (lf 981894680869027912) (lf 10268893333) (lf 10268893333)) (node (lf 680003) (lf 1135007169977516086) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 1004413780866187334) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359031) (lf 127550328897572) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 900819985864507408) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 9150593976835685220424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 97859890610184) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 8707709980683172020280) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9739988966106397196292) (lf 918841536568459288) (lf 1099008059235991644) (lf 9739988966106397196292)) (node (lf 8929043885775664726162) (lf 918820090991198236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101255833) (lf 860288693830090772) (lf 15101255833) (lf 15101255833)) (node (lf 114852675792889672121417788) (lf 765688908641288204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 138550546030716) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 1117015860944044078) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 860290894866645042) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 9003056024455457079316) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 1008919577168183374) (lf 14698127515) (lf 14698127515)) (node (lf 15369543813) (lf 1116994970222854202) (lf 15369543813) (lf 15369543813)) (node (lf 1908937) (lf 1044946177043005514) (lf 1908937) (lf 1908937)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 1135017065582231568) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 8265123242996786741326) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980582645) (lf 1098969576328445960) (lf 16980582645) (lf 16980582645)) (node (lf 3252619) (lf 1062950674377703480) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667195420) (lf 9003056046445689634876) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 9297861658262689251352) (lf 1908921) (lf 1908921)) (node (lf 8781650092016033906830) (lf 105014769303560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 107758314094600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 107212853215260) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 927827290380304412) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 105015977410596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 909407) (lf 7748524300655548481548) (lf 909407) (lf 909407))) (node (node (lf 10537312389) (lf 900827140340645946) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311901) (lf 123157382692928) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 945860937456959544) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 101161244229668) (lf 3359007) (lf 3359007))) (node (node (lf 103914654638229) (lf 1135043456478969976) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 963882476215304256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726093) (lf 115461539463250) (lf 15906726093) (lf 15906726093)) (node (lf 3162451) (lf 107763548586026) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 107214597963792) (lf 115462009143366) (lf 1089541)) (node (lf 7315218445) (lf 9297996766251510611992) (lf 7315218445) (lf 7315218445)) (node (lf 14161584277) (lf 129757338238984) (lf 14161584277) (lf 14161584277)) (node (lf 16712114361) (lf 115454895603720) (lf 16712114361) (lf 16712114361))) (node (node (lf 112160656171140) (lf 107214597963822) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361651925142) (lf 9150503880653881835548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 129755190755364) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 945837291111481364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 117660831105088) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1008923976355545174) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 909834889686761540) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 1044943972181000228) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 1116978477548142608) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 7896125307828606435400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941737) (lf 882782497342062600) (lf 1941737) (lf 1941737)) (node (lf 3318163) (lf 8707709977384637136946) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 138549404860432) (lf 129756465823826) (lf 1006706695)) (node (lf 11289920815357227327522) (lf 8265060162915189489688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14430134423) (lf 9396019212) (lf 14430134423) (lf 14430134423)) (node (lf 16846119099) (lf 6272640659568023879692) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971768328) (lf 12080930880) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622837) (lf 109955995140142) (lf 16711622837) (lf 16711622837)) (node (lf 1585337444088922204) (lf 1004410480452206634) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 7748524305053594992660) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1117002671837872200) (lf 12416393365) (lf 12416393365)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 945864786217418822) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277113) (lf 1099005860212703268) (lf 3277113) (lf 3277113))) (node (node (lf 6509830173) (lf 109955995140112) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 8265069198701746569292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 108856349065224) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 8707746009480191049784) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812045835) (lf 981891931351760920) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 918833290499686428) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040033) (lf 1004411578487455764) (lf 2040033) (lf 2040033)) (node (lf 139105067180221) (lf 6936777489418304241676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 100066497396790) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 918834391621926966) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 945860937054306354) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 11140382756) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 14698111115) (lf 14698111115)) (node (lf 56630687899719) (lf 9298059835337991585850) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960491) (lf 14094426194) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 134151559610406) (lf 3260741) (lf 3260741))) (node (node (lf 1368227) (lf 1117004865827602448) (lf 1368227) (lf 1368227)) (node (lf 129756131049668) (lf 9298140915524447191126) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712114357) (lf 11408850952) (lf 16712114357) (lf 16712114357)) (node (lf 3506553) (lf 8560172059089269456956) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 123156241842243) (lf 891820484533469252) (lf 1335429)) (node (lf 7181033515) (lf 918817891967942680) (lf 7181033515) (lf 7181033515)) (node (lf 12470512453668972421186) (lf 122608700391432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393833) (lf 945864778902454280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42333143965709) (lf 927848736091652124) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 1116978477548437532) (lf 65424633159703) (lf 65424633159703)) (node (lf 999919527894007962) (lf 108864469516324) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105583) (lf 9395994636) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 927851486481334344) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 1098983324787834936) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 103360267517988) (lf 3490079) (lf 3490079))) (node (node (lf 846764701413228692) (lf 819738698689216528) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729259986953) (lf 1135019264605519936) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598604) (lf 1098993770618060882) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293523) (lf 8560181056392919564330) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630585349) (lf 13086752784) (lf 134153707094086) (lf 4630585349)) (node (lf 7315365901) (lf 1008889885857677336) (lf 7315365901) (lf 7315365901)) (node (lf 2007189) (lf 860280996711710732) (lf 2007189) (lf 2007189)) (node (lf 2056315) (lf 81373255860236) (lf 2056315) (lf 2056315))) (node (node (lf 3154239499) (lf 13086752814) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558553) (lf 9298122869240100470812) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 1004410480183771174) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067521) (lf 91269397528596) (lf 8658067521) (lf 8658067521))) (node (node (lf 31337759301641) (lf 123158389325888) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806492703664705601592) (lf 1117012566435889242) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 945863686705791044) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1062960569982205988) (lf 3457327) (lf 3457327))) (node (node (lf 1269903) (lf 123151745138704) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 9298077857433082495048) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 765693303332175880) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 11946131506) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 107212584632344) (lf 16375513180) (lf 11208351879)) (node (lf 100617462112403) (lf 8265123213309972791320) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 1044940126306500620) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558109) (lf 91268860657676) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3422724115) (lf 113262785364046) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 138546787123246) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 11409285162) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293443) (lf 115458653700116) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 981896882039767116) (lf 3959660571) (lf 3959660571)) (node (lf 11953832472922519257092) (lf 8265060179407863906358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 1062958376529264710) (lf 15638257865) (lf 15638257865)) (node (lf 3506491) (lf 6936741474914936373286) (lf 3506491) (lf 3506491))) (node (node (lf 4362346513) (lf 136347495432208) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 9298122895628379537484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675405039932162148) (lf 6174310408) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3244397) (lf 111063023042616) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033287691) (lf 1116999920173121560) (lf 5033287691) (lf 5033287691)) (node (lf 134702322573461) (lf 1135006072613863452) (lf 134702322573461) (lf 134702322573461)) (node (lf 2039961) (lf 9932890132) (lf 2039961) (lf 2039961)) (node (lf 139104664527037) (lf 7305739392490930634764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1243008891927830546) (lf 927848737836482614) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 9224227824150620029082) (lf 900822192135667770) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1062954527366152242) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 846770192460890148) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069845) (lf 1117010368419266646) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217785703672605851654) (lf 9298077849736501100602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 778332) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 6936804527508742930474) (lf 3260743) (lf 3260743))) (node (node (lf 1368103) (lf 1117005965339246608) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 9298276025712291807322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298276040563618513076) (lf 97862709297160) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3391869) (lf 111063291478076) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 107212584452112) (lf 127556503011396) (lf 1335431)) (node (lf 128654337392778) (lf 900818891721736216) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698602707) (lf 122609103093768) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515448) (lf 13556596744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 81000833945388945089052676) (lf 1008895937198424092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 7896107269240841109532) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 1564708) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 8560235083095773691916) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 1135009371618508858) (lf 10268893331) (lf 10268893331)) (node (lf 1135011022429913244) (lf 1135017069340753992) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443613413) (lf 12819333180) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 909834881834975268) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 1008889885857349648) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 1008923970718318656) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 1062977068226936936) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 11409260586) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 113262784528400) (lf 13556744266) (lf 2483200005)) (node (lf 1351139265865875468) (lf 7600959361861928157208) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 65426781003847) (lf 860288693293219852) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 765688905285795852) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 113262784528430) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271937331224) (lf 9150593952646429409308) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778331) (lf 14966636582) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 7231970434992514236436) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330320810210796666888) (lf 138551552344128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 1135043457619820664) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 15838576676) (lf 3195187) (lf 3195187))) (node (node (lf 1564823) (lf 112162266251280) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 9298086864632337252424) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 81370034634760) (lf 16577896691) (lf 16577896691)) (node (lf 3162467) (lf 7231970454783723536440) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 89620398735384) (lf 8707908153360427843666) (lf 13356032135)) (node (lf 133603213631667) (lf 9298167903037351002136) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 122605478903828) (lf 2040023) (lf 2040023)) (node (lf 68726792364093) (lf 6789167508031340363788) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570256915) (lf 123157383241824) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 963882476215304238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 1044940128319766570) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 1135019267223158860) (lf 6107389979) (lf 6107389979)) (node (lf 13758963909) (lf 900822184887844922) (lf 13758963909) (lf 13758963909)) (node (lf 15638241481) (lf 14966931530) (lf 15638241481) (lf 15638241481)) (node (lf 3440961) (lf 103365233573926) (lf 3440961) (lf 3440961))) (node (node (lf 15100813469) (lf 963880277192015888) (lf 15100813469) (lf 15100813469)) (node (lf 59929625468997) (lf 9150593979034708475980) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712114419) (lf 846767993437601800) (lf 16712114419) (lf 16712114419)) (node (lf 3195253) (lf 129754720993336) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10403029131) (lf 107212853067804) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460757) (lf 9297978754052024352796) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253129368) (lf 122605479362580) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153060609606910140) (lf 103363488743436) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 99516071190675) (lf 1008906383028650038) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575931) (lf 1008908583192756282) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 882810542673657912) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1044928579017981988) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 1117012565295038554) (lf 51131384569869) (lf 51131384569869)) (node (lf 113812943986823) (lf 918844280247222336) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 15571083368) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 8707691958588081111082) (lf 3260747) (lf 3260747))) (node (node (lf 10847144907794593103878) (lf 1135026961187029008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 1564767) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 12616957960) (lf 7986667575) (lf 7986667575)) (node (lf 3539325) (lf 127555966140476) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 1062952873400959036) (lf 155655)) (node (lf 1035927981061849222) (lf 8043483061248158040088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 12818087944) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 909834881834975240) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476885643) (lf 837759151358033948) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574676) (lf 9297996768450533867548) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626072694811) (lf 122606686879780) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056863) (lf 107761535320076) (lf 1056863) (lf 1056863))) (node (node (lf 10537345173) (lf 102265520652346) (lf 10537345173) (lf 10537345173)) (node (lf 68723570860061) (lf 113261777895488) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 12819300408) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 882806686598234148) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 1117002666804314176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 16376127604) (lf 8389501005) (lf 8389501005)) (node (lf 3440975) (lf 8560136020396645777450) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 12080930832) (lf 9003056050843736145988) (lf 1335443)) (node (lf 7315218469) (lf 7527091320773662916632) (lf 7315218469) (lf 7315218469)) (node (lf 2007251) (lf 12818546696) (lf 2007251) (lf 2007251)) (node (lf 17249018101) (lf 15570108424) (lf 17249018101) (lf 17249018101))) (node (node (lf 112159649513604) (lf 1135014318951071772) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968320663) (lf 7896125283639350624284) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 14966030372) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 882786895388770324) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 113260637044800) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1117004869854494796) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1098983325056270396) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 1098986069003108388) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 918820090991050768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979623499) (lf 1135030259721961536) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 765688905285599240) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 6936804531906789441586) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 123158389325840) (lf 9003056054142271029322) (lf 13221666949)) (node (lf 32439284424723) (lf 9298059816646293913624) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038389123694614) (lf 1004411577950584844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315707) (lf 76971988254732) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224988445433233416) (lf 138551552344110) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416639129) (lf 112162266251310) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 828755796300333098) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 882786896999645204) (lf 2105569) (lf 2105569))) (node (node (lf 12416393367) (lf 981894683016511560) (lf 12416393367) (lf 12416393367)) (node (lf 1614019) (lf 7527172402059630149686) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 13289119814) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424567) (lf 129749620588580) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 1008906378532012048) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 9298167929425630068808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 101158828146696) (lf 16577880243) (lf 16577880243)) (node (lf 3178857) (lf 9002857885863061717048) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205138888510980100) (lf 927848735823216664) (lf 9003074085033454960744) (lf 9740205138888510980100)) (node (lf 8929061900174174208146) (lf 837768497206870044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14430052505) (lf 1004406080929234964) (lf 14430052505) (lf 14430052505)) (node (lf 114852675792886373586534460) (lf 8560054939110678544396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 138551552802940) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 1135043453861691438) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 765703198936973348) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 1008919579315667022) (lf 12550627475) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 1135009369000771642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 1062960575552520266) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 115459861659686) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 963882476215304208) (lf 319523) (lf 319523)) (node (lf 112713566560397) (lf 9298140911126400680014) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 846770192460890120) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 7453367414664683094076) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 10939293742) (lf 9003074060844199149628) (lf 1106053)) (node (lf 15570763942) (lf 98966247424024) (lf 15570763942) (lf 15570763942)) (node (lf 1728595) (lf 122606955347976) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1098986069003108360) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143932939) (lf 900827138327379996) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772796951) (lf 963856087936139292) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855819) (lf 122608163455012) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 891789698207891468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147990677) (lf 918836589504331834) (lf 12147990677) (lf 12147990677)) (node (lf 8389107741) (lf 136351522422848) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1004418177973239864) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 1062950674377408548) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638221) (lf 1135043458626453624) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646665) (lf 981896874993221696) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 1044950575089516626) (lf 16980484325) (lf 16980484325)) (node (lf 3195219) (lf 8560172049193664806954) (lf 3195219) (lf 3195219)))) (node (node (node (lf 872488965) (lf 102265520603152) (lf 13288308806) (lf 872488965)) (node (lf 4093943821) (lf 900803493190172696) (lf 4093943821) (lf 4093943821)) (node (lf 16443400341) (lf 860268902083624972) (lf 16443400341) (lf 16443400341)) (node (lf 17249018041) (lf 1062964968028782600) (lf 17249018041) (lf 17249018041))) (node (node (lf 1171471) (lf 102265520603182) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 134153237332004) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 81370034765844) (lf 2105473) (lf 2105473))) (node (node (lf 7896026202252887867526) (lf 119857706909760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 1117010367412633686) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 13154902084) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 1062958370958917668) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 1134992876326060048) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105581) (lf 9395339272) (lf 2105581) (lf 2105581)) (node (lf 3375457) (lf 107764085456946) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 138551552344080) (lf 134154512400466) (lf 2617319431)) (node (lf 11289920813158002606098) (lf 9150503878454858579992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650887) (lf 14966423564) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 6567788564747913576460) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 13087703104) (lf 1204243) (lf 1204243)) (node (lf 136901614280857) (lf 112155286831150) (lf 136901614280857) (lf 136901614280857)) (node (lf 1585320401457348640) (lf 891817740988891178) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 8707754996888236507156) (lf 3219847) (lf 3219847))) (node (node (lf 12416458905) (lf 927853684363739212) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 9298059833138968330294) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311496) (lf 1004418178912763974) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3359035) (lf 1099008059235991588) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 112155286831120) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 9298086866831360507980) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 111055640756232) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 108863999754296) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2885787659) (lf 1008895936929988632) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025331) (lf 981883685282988060) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843353) (lf 909832138022010900) (lf 1843353) (lf 1843353)) (node (lf 141304224719085) (lf 97865930522636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 107214598045750) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 1008906384169500726) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1004418177570586674) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 91265639432228) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 981902379597906006) (lf 14698373275) (lf 14698373275)) (node (lf 47833655336967) (lf 7896125300132025040954) (lf 47833655336967) (lf 47833655336967)) (node (lf 7181262891) (lf 14093639762) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 6789203553321033809962) (lf 3293509) (lf 3293509))) (node (node (lf 1400995) (lf 1135019264605519888) (lf 1400995) (lf 1400995)) (node (lf 112713499443340) (lf 9298167937122211463254) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549861) (lf 93464662720520) (lf 16980549861) (lf 16980549861)) (node (lf 3539321) (lf 8707746011679214305340) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 138551552344099) (lf 111063828348996) (lf 1597573)) (node (lf 7181131819) (lf 1008889885857529880) (lf 7181131819) (lf 7181131819)) (node (lf 12470404365078690807826) (lf 108864469516296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122665) (lf 108857825738760) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5167521805) (lf 963877533110681628) (lf 5167521805) (lf 5167521805)) (node (lf 93696104730989123407855638) (lf 1134992876326354972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 122608834625572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 1008908582051905594) (lf 3691192343) (lf 3691192343)) (node (lf 139100905971869) (lf 963880283500363848) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906709733) (lf 1099000916973879352) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1044938474622779428) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 83567178874896) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 57729259970569) (lf 1008919572671742016) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 127556167467100) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 111062083518506) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 109964249595920) (lf 8707809067571555745862) (lf 1409392645)) (node (lf 1351112876378849292) (lf 1116976278525181976) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16443285653) (lf 765688908842614796) (lf 16443285653) (lf 16443285653)) (node (lf 8389615707) (lf 666609716838957068) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154239495) (lf 109964249595950) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492372788972978204) (lf 1004413778718703654) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658034785) (lf 93468420816916) (lf 8658034785) (lf 8658034785))) (node (node (lf 18143619751945) (lf 136350381572160) (lf 18143619751945) (lf 18143619751945)) (node (lf 96718788228421268288241696) (lf 1135026964945403994) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 1004418178778546244) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 14093533220) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 136347495284752) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 7896134315027861192776) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 846758097832804360) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 127555295051826) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 107214464548888) (lf 129757942218856) (lf 13355835527)) (node (lf 133602945179827) (lf 9150566928849641881624) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 1062954524816015372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 7748380185467472363532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 117660831875158) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 918844280247222318) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 14966669354) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 9932865556) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 1008918477656555596) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 9150503894947532996662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 1099000917913403462) (lf 1908967) (lf 1908967)) (node (lf 3350935) (lf 8707628905994274553894) (lf 3350935) (lf 3350935))) (node (node (lf 6509830161) (lf 138546787123216) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 8265123241897275113548) (lf 59929625469003) (lf 59929625469003)) (node (lf 1675407238955417700) (lf 127550328438792) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3285391) (lf 115461069619256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885902347) (lf 1134996726496591896) (lf 2885902347) (lf 2885902347)) (node (lf 103916265447573) (lf 819740898383806492) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950537) (lf 14966489108) (lf 16711950537) (lf 16711950537)) (node (lf 1153060609606975724) (lf 101164465455116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1243006692703223812) (lf 963877534855512118) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150619963546) (lf 918836590645182522) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1062972119552196658) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 882798990016725028) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 9150593969139103825978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1826908) (lf 15906726059) (lf 15906726059)) (node (lf 3424585) (lf 7231952432688632627242) (lf 3424585) (lf 3424585))) (node (node (lf 30239724199943) (lf 1008923970718318608) (lf 30239724199943) (lf 30239724199943)) (node (lf 129756131000460) (lf 9298276029010826690656) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023543) (lf 846777889042399240) (lf 2023543) (lf 2023543)) (node (lf 3416479) (lf 909830484996472892) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 89620666875920) (lf 129755526299716) (lf 1597575)) (node (lf 1053944578863022218) (lf 918833290231250968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16309248211) (lf 1564680) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 111056849027080) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112710479093899) (lf 1008913529384468508) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669491) (lf 8043681221830785957916) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 778276) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 1044912086343974924) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 1135014320964337722) (lf 10268893319) (lf 10268893319)) (node (lf 138551150198940) (lf 927853685504589900) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906676933) (lf 12617244732) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 13153894436) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 1116976278524854288) (lf 778273) (lf 778273)) (node (lf 15638012101) (lf 1135024762163740736) (lf 15638012101) (lf 15638012101)) (node (lf 1958123) (lf 1099005865245966440) (lf 1958123) (lf 1958123)) (node (lf 3473751) (lf 127554758180906) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630683653) (lf 117658683621392) (lf 127556905664586) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 7896107267041817853976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248672326) (lf 860290892316508172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599019) (lf 828739301008506892) (lf 16980599019) (lf 16980599019))) (node (node (lf 113259295359110) (lf 119857706909742) (lf 113259295359110) (lf 113259295359110)) (node (lf 1405189058262908952) (lf 9298167905236374257692) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 1004418176765280294) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 103364025614356) (lf 2105597) (lf 2105597))) (node (node (lf 10330428900450345598996) (lf 918844288233209928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 900819985864589366) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1062972120760156228) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 16375513124) (lf 3277107) (lf 3277107))) (node (node (lf 1826967) (lf 123157382692880) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 8265123239698251857992) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 1062930883167813640) (lf 16846332147) (lf 16846332147)) (node (lf 3228003) (lf 103366441533496) (lf 3228003) (lf 3228003)))) (node (node (node (lf 891803995751956615) (lf 107212584779800) (lf 9003056058540317540434) (lf 891803995751956615)) (node (lf 133603213598867) (lf 9298275989428408090648) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761433) (lf 1004396185324437524) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658419804) (lf 6936741460621285212172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570453523) (lf 123158390014048) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 1008918473160097838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1062954526829281322) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 8707809040083765051412) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 1135019269370642508) (lf 10537361555) (lf 10537361555)) (node (lf 15369576645) (lf 918836583665762362) (lf 15369576645) (lf 15369576645)) (node (lf 1908965) (lf 945866985240674378) (lf 1908965) (lf 1908965)) (node (lf 3473729) (lf 8707709970787567370278) (lf 3473729) (lf 3473729))) (node (node (lf 15100813465) (lf 981894675969933328) (lf 15100813465) (lf 15100813465)) (node (lf 51132458639373) (lf 9298167931624653324364) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320629) (lf 882796790993436680) (lf 136905641320629) (lf 136905641320629)) (node (lf 3277173) (lf 134152767569976) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11476770955) (lf 98966986522652) (lf 11476770955) (lf 11476770955)) (node (lf 846777897163571348) (lf 837755296893321244) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1794139) (lf 1044940126843371540) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 846753701934104588) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99516339626131) (lf 1008913531129298998) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026781) (lf 1116994974249844794) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1004410481391730744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 1062942977795899428) (lf 3490073) (lf 3490073))) (node (node (lf 85835946946058649289785356) (lf 1117012567442522202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118210990497927) (lf 927851479636181056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 15838576703) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 7231970447087142141994) (lf 3293515) (lf 3293515))) (node (node (lf 10847144912192639614982) (lf 1135030259721961488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 127556167467103) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 103360267517960) (lf 16712130803) (lf 16712130803)) (node (lf 3359103) (lf 129754989428796) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155659) (lf 3539327) (lf 1098981670956793916) (lf 155659)) (node (lf 1515687) (lf 8264843990133075312664) (lf 1515687) (lf 1515687)) (node (lf 1071978770998050958) (lf 14965571592) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 13153894408) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 878304192388087836) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925844) (lf 900805692213428252) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 104576584825608357357961242) (lf 105014769303588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 8707745985290935238668) (lf 1007735) (lf 1007735))) (node (node (lf 12147957909) (lf 107214866481210) (lf 12147957909) (lf 12147957909)) (node (lf 4362575901) (lf 117659824472128) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 12348809272) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 891813885987192868) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186381) (lf 1135030262339436640) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486430125394151096454) (lf 1135017065582231616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 16375513183) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3457359) (lf 8707709972986590625834) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 13087703056) (lf 111063962566726) (lf 1597587)) (node (lf 4093992973) (lf 8264961083723387158552) (lf 4093992973) (lf 4093992973)) (node (lf 1728661) (lf 127556167467016) (lf 1728661) (lf 1728661)) (node (lf 141303956283577) (lf 15838576648) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 112160656171146) (lf 12080930862) (lf 112160656171146) (lf 112160656171146)) (node (lf 7010591510958326464662) (lf 8043699236229295472668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 127556167467044) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 909808493555646484) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 113262784528448) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1135019268364009548) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 891820491177246788) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 13288128548) (lf 3326247) (lf 3326247))) (node (node (lf 1319067) (lf 963856087935844368) (lf 1319067) (lf 1319067)) (node (lf 50032947060747) (lf 1135043453861691456) (lf 50032947060747) (lf 50032947060747)) (node (lf 1958125) (lf 828739301008310280) (lf 1958125) (lf 1958125)) (node (lf 3244381) (lf 101167015591986) (lf 3244381) (lf 3244381)))) (node (node (node (lf 107762072780933) (lf 136350381572112) (lf 14093615186) (lf 107762072780933)) (node (lf 63225878470707) (lf 7896125281440327368728) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134471) (lf 909832137485139980) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 1044912086343516172) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784716) (lf 102266662314042) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622839) (lf 123157382692910) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 860290894329774122) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349909) (lf 1008916278633300040) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 7896107283534492270646) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311524) (lf 13288333382) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506487) (lf 134148203970596) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 1116992771199516688) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 9298276015816687157320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 103358119837704) (lf 16846315731) (lf 16846315731)) (node (lf 3211625) (lf 107764488110136) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205143286557491204) (lf 963859940656201752) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273685835922) (lf 98966516006940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868569) (lf 882810540257738772) (lf 16711868569) (lf 16711868569)) (node (lf 139105067245805) (lf 8707628891700623392780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 100067638247478) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 1004410480989077554) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 846767993437601828) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 7527172404258653405242) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 11140825126) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 981896874993221648) (lf 352291) (lf 352291)) (node (lf 130305886871693) (lf 9298167932724164952142) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712114405) (lf 882798990016725000) (lf 16712114405) (lf 16712114405)) (node (lf 3424633) (lf 107764756545596) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 113262784528419) (lf 7453376426261984362564) (lf 1138821)) (node (lf 1400875) (lf 819738698689396760) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 122607894986760) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 909835981346619400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140957189) (lf 918823944650850332) (lf 1140957189) (lf 1140957189)) (node (lf 31339772698647) (lf 981870486714056732) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407790235) (lf 107764957872164) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 111060070252556) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 927843788759089210) (lf 12147925125) (lf 12147925125)) (node (lf 103916399665309) (lf 138550545711168) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564549) (lf 1044940129259290680) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 882808885621522468) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 702645106632753168) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 1008918473160097856) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676941) (lf 1062964973599031378) (lf 15906676941) (lf 15906676941)) (node (lf 3227987) (lf 8707746001783609655338) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409359877) (lf 107214866432016) (lf 127556637229126) (lf 1409359877)) (node (lf 7315365925) (lf 918817891968090136) (lf 7315365925) (lf 7315365925)) (node (lf 2007237) (lf 105012755988492) (lf 2007237) (lf 2007237)) (node (lf 16712016057) (lf 129749620588552) (lf 16712016057) (lf 16712016057))) (node (node (lf 3154255887) (lf 107214866432046) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 134155384815652) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067577) (lf 1044916484390027284) (lf 8658067577) (lf 8658067577))) (node (node (lf 1253401) (lf 119859854393408) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 1135024765922148438) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 13154115652) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 13556596772) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 109955994992656) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 8265060189303468556360) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105577) (lf 76971988058120) (lf 2105577) (lf 2105577)) (node (lf 3408225) (lf 882803389674061874) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 15570108508) (lf 4764803079)) (node (lf 11289920815357025861650) (lf 9298077831044803428376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430036119) (lf 945860934504169484) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 6936723446222775697420) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 109964250480712) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 113254932676654) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 909832139498405930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 8560199058696801173524) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635278484) (lf 927853686511222860) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55530505183301) (lf 7896125297933001785398) (lf 55530505183301) (lf 55530505183301)) (node (lf 1621361843598295112) (lf 108864469696582) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3391803) (lf 6567806593440074252326) (lf 3391803) (lf 3391803))) (node (node (lf 4362346521) (lf 119852807749648) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688581) (lf 8043744298613848326220) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 294920) (lf 2007157) (lf 2007157)) (node (lf 3178861) (lf 7748524324844804292664) (lf 3178861) (lf 3178861)))) (node (node (node (lf 5033271307) (lf 1008913529116033048) (lf 5033271307) (lf 5033271307)) (node (lf 103915996995733) (lf 1008905283047260188) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040009) (lf 1004413777510744084) (lf 2040009) (lf 2040009)) (node (lf 141304224719037) (lf 6936804511016068513804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1116992775226589238) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 105015306584114) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 801734195516096548) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 1008923975214694486) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 8265060181606887161914) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 14966997074) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 6936777505910978658346) (lf 3342661) (lf 3342661))) (node (node (lf 1466531) (lf 963883575726948368) (lf 1466531) (lf 1466531)) (node (lf 1062962225558880396) (lf 9150593986731289870426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549813) (lf 1062942977795899400) (lf 16980549813) (lf 16980549813)) (node (lf 3187075) (lf 9002893916859104002108) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 138549404860483) (lf 115461874925636) (lf 1138823)) (node (lf 102266058326154) (lf 819754098428919832) (lf 102266058326154) (lf 102266058326154)) (node (lf 12470512451469747699730) (lf 122608834625544) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 1062958370958917640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946263557) (lf 981874339434151964) (lf 1946263557) (lf 1946263557)) (node (lf 93696104730989123407757334) (lf 7527172387765978988572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331803290) (lf 111063492804644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 129751768203276) (lf 2105535) (lf 2105535))) (node (node (lf 5838675991) (lf 1008913531397734458) (lf 5838675991) (lf 5838675991)) (node (lf 103916332548252) (lf 981894682009878600) (lf 103916332548252) (lf 103916332548252)) (node (lf 16443580645) (lf 882810542942093372) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1062952873400696868) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 900803493189845008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1477237857281687620) (lf 1135020364117164096) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449960495) (lf 129755190755420) (lf 7449960495) (lf 7449960495)) (node (lf 3359063) (lf 8707773023381373927466) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 112161125400592) (lf 9002956972751445442630) (lf 2483134469)) (node (lf 1351139265865924644) (lf 1134990677303099416) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 134154513055892) (lf 860285394758287372) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389615675) (lf 8559955859918876213260) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 112161125400622) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 9150566931048665137180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 12819152934) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 6936804515414115024916) (lf 8658034753) (lf 8658034753))) (node (node (lf 31337759285257) (lf 136352529055808) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 1117015864970772576) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 107764958068804) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 753700) (lf 3522863) (lf 3522863))) (node (node (lf 1826971) (lf 12080119824) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 8265069196502723313736) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 882786895388639240) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 134152364916786) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 134155988795496) (lf 11208417415)) (node (lf 133603213615283) (lf 9298140881439586730008) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843415) (lf 1098983321835044876) (lf 1843415) (lf 1843415)) (node (lf 68727329366077) (lf 747674510131773452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422740499) (lf 119858848358490) (lf 3422740499) (lf 3422740499)) (node (lf 94902964506261946789871642) (lf 1008916274136809518) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 945860936517435434) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 127553281785876) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 1008918479804039244) (lf 3959644179) (lf 3959644179)) (node (lf 11953940559313576148996) (lf 9150593966940080570422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 13557555274) (lf 16712016103) (lf 16712016103)) (node (lf 3375425) (lf 6936804525309719674918) (lf 3375425) (lf 3375425))) (node (node (lf 6510092321) (lf 918844280247222288) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688525) (lf 9150566957436944203852) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675407239156768868) (lf 129749620129800) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3482023) (lf 12348784696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033517067) (lf 1135014318682636312) (lf 5033517067) (lf 5033517067)) (node (lf 134702859493557) (lf 7379517370382741323804) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711950489) (lf 1004418175557320724) (lf 16711950489) (lf 16711950489)) (node (lf 9445872513900345131196) (lf 8707691942095406694412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1243008891726479364) (lf 981884785264377910) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 927843789899939898) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1098983324385181746) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 11408850980) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393167559) (lf 9298167921729048674362) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 15570821224) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 101166478721066) (lf 3162443) (lf 3162443))) (node (node (lf 56628540203047) (lf 1117010363385823248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 122606687084582) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 12348489736) (lf 8121147479) (lf 8121147479)) (node (lf 3441021) (lf 115461338054716) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204363) (lf 107212852920336) (lf 134153572876356) (lf 1204363)) (node (lf 1053944578863022218) (lf 1008905282778824728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698569875) (lf 778248) (lf 14698569875) (lf 14698569875)) (node (lf 16712130805) (lf 1062960569982205960) (lf 16712130805) (lf 16712130805))) (node (node (lf 112710479093893) (lf 1116982328255512604) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 8265042150715703230492) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1826852) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 1098955282677727244) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 109962102112320) (lf 12282175639) (lf 12282175639)) (node (lf 1135011022429913244) (lf 963882482523619404) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547845) (lf 14966816828) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 107758314094628) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 98966515712016) (lf 221199) (lf 221199)) (node (lf 127556839325892) (lf 1008926169741606976) (lf 127556839325892) (lf 127556839325892)) (node (lf 1958119) (lf 1099008064269221996) (lf 1958119) (lf 1958119)) (node (lf 3490135) (lf 129753781469226) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630814725) (lf 117660831105040) (lf 129755928952906) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 8043681219631762702360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 882810539720867852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599003) (lf 846753699786424332) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 123156241842222) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 9298275991627431346204) (lf 12416639157) (lf 12416639157)) (node (lf 778319) (lf 1099000915765919782) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 846758099980615700) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345598984) (lf 927851487487967304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 918834384642506806) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 1098986074036666436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 1044950569250865188) (lf 3309875) (lf 3309875))) (node (node (lf 1564815) (lf 136351522422800) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 9150566955237920948296) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 91262015537160) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 7748479288848530505784) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13745036271623) (lf 900827138058944536) (lf 1062977062656868444) (lf 13745036271623)) (node (lf 6863008549520194945170) (lf 85766202310684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101255881) (lf 860285395295158292) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658419772) (lf 7231889365801174908940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659219) (lf 136351522775160) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 1117004865827602478) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 1098983323848310826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1062930883168403476) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 963883583041880142) (lf 10537361547) (lf 10537361547)) (node (lf 13490495621) (lf 981886979388473402) (lf 13490495621) (lf 13490495621)) (node (lf 16712016101) (lf 1004418179181199434) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497))) (node (node (lf 123156108116120) (lf 1008916274136809488) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928551661581) (lf 9298276018015710412876) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549875) (lf 11140382728) (lf 16980549875) (lf 16980549875)) (node (lf 3309941) (lf 8707809059874974351416) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13624254603) (lf 107214464581660) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925874) (lf 7379535384781250838556) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133398278219) (lf 1062954525352886292) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204256956) (lf 8560136003903971360780) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10537312403) (lf 1116999922186387510) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 1135009372759359546) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 891817741928415288) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 11945787428) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 1135026963804553306) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127007083520135) (lf 963880277192015936) (lf 127007083520135) (lf 127007083520135)) (node (lf 15772246187) (lf 15839256684) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 7453331375972059414570) (lf 3342667) (lf 3342667))) (node (node (lf 12282290311) (lf 702645109048705048) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339913230) (lf 105012755791880) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 1044938474622779400) (lf 16712130791) (lf 16712130791)) (node (lf 3383707) (lf 134153036005436) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286739) (lf 10939293712) (lf 8707908141265799938108) (lf 286739)) (node (lf 1908903) (lf 9150287705672744402968) (lf 1908903) (lf 1908903)) (node (lf 1071978770998018190) (lf 122606686879752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 945863679390810120) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624500363) (lf 89620667170844) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 918820090991345692) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 122607492284452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 108861046964236) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626117) (lf 900822190994817082) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 119858847760448) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 14966784056) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 12348489764) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 1135030264486920288) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 927853678659469376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484331) (lf 16376389748) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 7305793452179133595690) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 100066497314832) (lf 8560199086184591867974) (lf 7158066364012550996100)) (node (lf 7315365931) (lf 7527109335172172431384) (lf 7315365931) (lf 7315365931)) (node (lf 16443400389) (lf 129755190755336) (lf 16443400389) (lf 16443400389)) (node (lf 16712114409) (lf 16375513096) (lf 16712114409) (lf 16712114409))) (node (node (lf 918820095354028164) (lf 13087703086) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925158) (lf 8265060165114212745244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 129749620351012) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 9932406804) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 117658683621440) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 1117005969366122574) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1004411581708681284) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 108857825738788) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 1008892084880637968) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 7600977402648716738632) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958121) (lf 846753699786227720) (lf 1958121) (lf 1958121)) (node (lf 3277149) (lf 846774592655032370) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 136352529055760) (lf 127557442535506) (lf 1105927)) (node (lf 11289668611578869858322) (lf 8043699234030272217112) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577650899) (lf 12818939916) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 1098955282677268492) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784712) (lf 107214867431482) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416622745) (lf 136351522422830) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 882810541734133802) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 10805780629) (lf 1008916280780783688) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760200) (lf 14966898758) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211577) (lf 1062977062656868388) (lf 3211577) (lf 3211577))) (node (node (lf 4362346525) (lf 900822184887795728) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 8043708269816829296716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 107756703219720) (lf 16846315699) (lf 16846315699)) (node (lf 3260777) (lf 882806688208945208) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1138699) (lf 963877532842246168) (lf 1138699) (lf 1138699)) (node (lf 103916265447603) (lf 900818891990171676) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843401) (lf 891817739512496148) (lf 1843401) (lf 1843401)) (node (lf 139105067245757) (lf 9002776796880513089548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393243) (lf 900819993112412214) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 891803990382395428) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 1135020366734786638) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 9150485882748046737466) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 129753513033766) (lf 3227973) (lf 3227973))) (node (node (lf 417827) (lf 1008918473160097808) (lf 417827) (lf 417827)) (node (lf 130305886822541) (lf 8265123247394833252438) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641205941) (lf 891806189405683720) (lf 136905641205941) (lf 136905641205941)) (node (lf 3449251) (lf 882808887232200764) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 119857706909763) (lf 108864805060676) (lf 1204357)) (node (lf 3959808043) (lf 900803493190025240) (lf 3959808043) (lf 3959808043)) (node (lf 50033618214931) (lf 107764957872136) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 13288128520) (lf 2039929) (lf 2039929))) (node (node (lf 1946296333) (lf 927831143905607708) (lf 1946296333) (lf 1946296333)) (node (lf 30239992635415) (lf 1008892084880932892) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 122608700391460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105591) (lf 115458116829196) (lf 2105591) (lf 2105591))) (node (node (lf 6641530511650192507012) (lf 963872585778118714) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100906021045) (lf 918844287226576968) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564517) (lf 1062972119954849848) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 12616957988) (lf 3473695) (lf 3473695))) (node (node (lf 720662262378037388) (lf 98966247243792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 1117004865827602496) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484301) (lf 1062972121699680338) (lf 16980484301) (lf 16980484301)) (node (lf 3277139) (lf 108863060230186) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483101701) (lf 10939269136) (lf 129755660517446) (lf 2483101701)) (node (lf 7315169293) (lf 981868287690801176) (lf 7315169293) (lf 7315169293)) (node (lf 1613973) (lf 122604942032908) (lf 1613973) (lf 1613973)) (node (lf 9445854497302812360888) (lf 666609713080860684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301739535) (lf 10939269166) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406604316) (lf 765703202493775910) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658067553) (lf 1062930883167944724) (lf 8658067553) (lf 8658067553))) (node (node (lf 13745439023113) (lf 123156241842240) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238779568160) (lf 1008926175378800730) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 14966882372) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 111056849027108) (lf 3408175) (lf 3408175))) (node (node (lf 1269911) (lf 117653515911184) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 9150503904843137646664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753462198504) (lf 81366276538376) (lf 140753462198504) (lf 140753462198504)) (node (lf 3440993) (lf 115460666966066) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 89620398587928) (lf 15838576732) (lf 4765048839)) (node (lf 102816619602099) (lf 8265069170114444247064) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650839) (lf 1004418175020449804) (lf 16577650839) (lf 16577650839)) (node (lf 68727732084829) (lf 7453232280287582666764) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1812111379) (lf 112162266964044) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424628740248) (lf 123151745286190) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1585337444088922144) (lf 12819185706) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 8707773011286746021908) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 963882483530252364) (lf 1269787) (lf 1269787)) (node (lf 11953940561512800755778) (lf 8043699250522946633782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16712016103) (lf 1044943978019749958) (lf 16712016103) (lf 16712016103)) (node (lf 3473723) (lf 6789167522324991524902) (lf 3473723) (lf 3473723))) (node (node (lf 6509830169) (lf 123151745286160) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675407239156768882) (lf 115454224138248) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3195245) (lf 891813887463702584) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2885804043) (lf 1116982327987077144) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460787) (lf 1116991674104348700) (lf 134702859460787) (lf 134702859460787)) (node (lf 1646745) (lf 12819005460) (lf 1646745) (lf 1646745)) (node (lf 141304224653501) (lf 7231952416195958210572) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 918841538581725238) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 102266661503034) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1044940128856637490) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 828755793682972708) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 1008923977362178134) (lf 1286173) (lf 1286173)) (node (lf 56630687883271) (lf 9150503897146556252218) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846266603) (lf 1564764) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 8707664936990316838954) (lf 3162439) (lf 3162439))) (node (node (lf 1315106069256880132) (lf 1008919572671741968) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129756131049612) (lf 9298167939321234718810) (lf 129756131049612) (lf 129756131049612)) (node (lf 16443547829) (lf 11945787400) (lf 16443547829) (lf 16443547829)) (node (lf 3219847) (lf 108864268189756) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 89620398407696) (lf 13154091076) (lf 1204359)) (node (lf 128655344099490) (lf 98966247571480) (lf 128655344099490) (lf 128655344099490)) (node (lf 12470512453668770955282) (lf 111063492804616) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259515496) (lf 1098987168514752520) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5167620109) (lf 981891931620196380) (lf 5167620109) (lf 5167620109)) (node (lf 101717107957927) (lf 7600959364060951412764) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 134149814779916) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 1116994973108994106) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198964) (lf 1008916279774150728) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638241477) (lf 1004410481660166204) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1098981670956531748) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413179532) (lf 918817891967762448) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13490512069) (lf 981902372551442496) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 134153237332060) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 115460130095146) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 113260637044752) (lf 115462277578826) (lf 4630618117)) (node (lf 1351139265865924620) (lf 7527172385566955733016) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1761367) (lf 1004400582834143244) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 747674506507878412) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 113260637044782) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 11140849702) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 101165002326036) (lf 8657838145) (lf 8657838145))) (node (node (lf 31338296188937) (lf 138549404860480) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705568800) (lf 1135030263480287328) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 15570108452) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 109963242962960) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 9150512912042392404040) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 9932275720) (lf 7718199347) (lf 7718199347)) (node (lf 3539297) (lf 8707809056576439468082) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355901063) (lf 837759151089598488) (lf 134156257230956) (lf 13355901063)) (node (lf 102816619585683) (lf 9150593950447406153752) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761481) (lf 105013292859412) (lf 1761481) (lf 1761481)) (node (lf 68727329235005) (lf 6567806579146423091212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 119859855130714) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 1117002666804314158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 105014769713194) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935))) (node (node (lf 3959644171) (lf 1117004870861127756) (lf 3959644171) (lf 3959644171)) (node (lf 11953940561512599404548) (lf 9298167919530025418806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 13556768842) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 7231970444888118886438) (lf 3408193) (lf 3408193))) (node (node (lf 10805813401) (lf 927851479636181008) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710733) (lf 9298140910026889052236) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028083) (lf 134148203511816) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178869) (lf 127555697705016) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9597722763) (lf 89620667023388) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 7527091322972686172188) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711753881) (lf 105013293318164) (lf 16711753881) (lf 16711753881)) (node (lf 1153060609606975676) (lf 7231970430594467725324) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243008891927830532) (lf 981891933365026870) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1548349) (lf 981886985428484154) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 860290895269298232) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 93464662720548) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486189767) (lf 9298276008120105762874) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 15570108511) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 828755796099006506) (lf 3244363) (lf 3244363))) (node (node (lf 10847144912193109418018) (lf 1008926169741606928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197556295) (lf 122608834625599) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 882808885621522440) (lf 8121147447) (lf 8121147447)) (node (lf 3506557) (lf 12617220156) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 10939121680) (lf 945863680062013508) (lf 1335435)) (node (lf 4093992997) (lf 1116991673835913240) (lf 4093992997) (lf 4093992997)) (node (lf 8929206034056095482002) (lf 1826824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 14093533192) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771370446980) (lf 1116999920441557020) (lf 85771370446980) (lf 85771370446980)) (node (lf 100617327796375) (lf 9150485866255372320796) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 122609640030244) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 9003056020057410568204) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 112161125400640) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149788) (lf 981896881033134156) (lf 138551150149788) (lf 138551150149788)) (node (lf 1099008067021611204) (lf 1004418178241675324) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162407) (lf 1044942872669356068) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 85766202163216) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 1135026961187029056) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 666609712007053320) (lf 1958095) (lf 1958095)) (node (lf 3359067) (lf 134151828045866) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 119857706909712) (lf 134153975529546) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 8265042148516679974936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1004410478438940684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 882782497342259212) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 123158389325870) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107974297) (lf 12080119854) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 860285396771553322) (lf 1843423) (lf 1843423)) (node (lf 2105593) (lf 8707709960891962720276) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462613) (lf 963880284506996808) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 1008906378532094006) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1099000917779185732) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1062964968028782628) (lf 3326259) (lf 3326259))) (node (node (lf 8191210140627507527822) (lf 100059853537296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 9298140907827865796680) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 93461307228168) (lf 16443662515) (lf 16443662515)) (node (lf 3309923) (lf 846777891189915704) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40133852274697) (lf 918823944382414872) (lf 1099005860212703324) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 900805692213280796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16711950551) (lf 1004400583371014164) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658288700) (lf 93467883945996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 136352529547384) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 1117005965339246638) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 860288695843356722) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 8707908119275567382548) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 981897981551394894) (lf 12550643867) (lf 12550643867)) (node (lf 13758931077) (lf 1008908577555349562) (lf 13758931077) (lf 13758931077)) (node (lf 2040041) (lf 111063492952138) (lf 2040041) (lf 2040041)) (node (lf 3522881) (lf 9002902911963730853926) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 1117002666804314128) (lf 1335331) (lf 1335331)) (node (lf 59929625468941) (lf 8265105228598277226574) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662517) (lf 945847186716147720) (lf 16443662517) (lf 16443662517)) (node (lf 3342709) (lf 1044936275599786040) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11476787339) (lf 819744752848519196) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 7527109337371195686940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133398278171) (lf 1062972117538930708) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 8707709956493916209164) (lf 1056891) (lf 1056891))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 4094124061) (lf 109963242963008) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 909832140437930040) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 97862709297188) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 1135026965952036954) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 981894675969933376) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 15838576735) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 103365502009386) (lf 3359055) (lf 3359055))) (node (node (lf 15503646887) (lf 7379400274593406222360) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 122604941836296) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 1062952873400696840) (lf 16712130775) (lf 16712130775)) (node (lf 3408255) (lf 8707809062073997606972) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p28015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b523cfc7fd0f3d1e563fe87948eff1ff43bf474b8ffa1d2a3a0c7fd0e811f4e3e987da8f4f1f4c3d347498fa61d223d2c7e10f491dde3f087768e8f1fbc3a347b98fda1ee2362c7ed0d891e263f687888d17201434547fb8ffe1a2a3e0c8030d151efe400868a8f7b1fec34544dd8f7a13723ddc7bb09b91ee63dc84dc8e231f0426e470f8f7e13720d1c71103451c3638781a28e131c340d146d58e12068a004c6d500111b4636880088d9b1b3400446c98d920022362c6c5001145261f983c685ab0c9416a42d9864a0b6216dc32505b5122625c8488890b12e4242443b897610ea21fc4bb087d110e25d8442887b12ec21e4441897611021fec4bd07f90ea619f83a8875b0cfc1d643a7867e0e9a20bc341082d133625b84cc899312dc26444cb896e132a89bc1eb226d44be260912ea253075489451238656448a846c4c12119445e0f59116a2170cac88550c38d6e430a86cc34721b1437e2e490dea19b0d1c866509d8676427286ac34721a942e61a190b8a1230d0c84850cb8982432a204c4c5081108560f58214843307ac10c421783d6085a1b1c34306c5123e260848e87930d1c1e443c3868e0f0a1e0c347078141de0f69076a0e707b48394403898a100a200c4c50801101e2628406854f0cb415342ab865a0aaa156c32d05590bd619582f485df0cac17742ed86560bb2101c1e9040509760f6825c84c307b4130441f8692107a1c3c345070d114e2618452854b0cb415242a9865a0aa2132c1ed04c9097e0f6825e84c707b4131421d83d608721c4c34507110e161a2838487030d141c04383868a0e0a1e2c34707890f1e1a383c6a0f7167c83d44978982125a249c4c1092512462608490892b130424a506f868e41ba268c4bf09a144b61a2912c843707ac10d419783da065a84fc32d213d451e068824b21c603d28a2c13b22871ebc37cc7e70df145060a98b308e171c2c0d1513f81ea44f687683548f3b1ed43ce47438fce1d0a89dc76b0fb944e6068911aa26f01fc10c51358de21f72899c5390a6218ba898c5870b1613ea897c169211944b602c853b071144ae0f6863f0c7209921aac33b06a944a625b86b70999449e31e86768e0f1d84383512583aa4462891c63f05dd133e25b84cea24316742cd84faa23f0cb408e82a4a23b1ebc3f2c7e70fc936ce6d98d9fa23a05dc0bc8d9ea23b36e40b98dac9b6736cc6d381751bf5446e19d803b01e643b41aa5119896e1adc26690c520f1445e1a3857d09f5445601f878e85e30cac1785113834a06bc0a65111835a06ec0a6510fa21a075c0d781908a6b14e429a86a88497079c125510d83ae0532885c63f05e142f635d90bca2130194883c7c90dbb1ea436e5105868a0e642978384a20702b411f42f386560bca880c32b0c7e0bca87fc15f0325086e2be8087043543f62818548a1f727540478a94a1f3281c047899a95db0e4c2818354942b285487c8ae5056e2bb287cc2b1056a2c2a50aca1f142a0acc50b50f7865616ec2df82f486af14241ab476b8f521daa378c7a90de143d62d685a70d5143ce28c86710be143c619d83db02ea4274877d0b521db1db4379c7530de543ae27484eb0c9543a627084e30c95439e34c869b06ea100219ac6af064607541838334a1cb1ac419950e38e6e1baa870c345098a130c1c447378fda1cda86fc0eb083d0a4e1938292a1bb1b6c3b250c38646430a86dc03106a5436603e83c28e5b1ff439650d78f5a1bfe3f986fe815318ec31c84fa814b029400680a8a1ab01f41e243d7a1aa406c1eb9012a1ab43541e883cf1d29435681e83dd1d19434e71283cf1c31434631e8678a19f054c24343d787ae0f3c74150cd80fa0f1a865c6410836124a864d0c920360f6c74a50c987b20f7c74150c79d22413c1ee9016a18b1d743d9c7b50f65430e0ea8336a18300fc06e8026a17f0cac32390bd8b361aa285dc4c10656192435450b980860d8a85bc5e10ced065e2e480eb04c106560ca81a5032d42d606880f4a16714140f750b180c642be38a86db8fde1b6a856c63f0d5142ae35d8672869f0cec1a750a98ca6174a853c33b06ad429604f8183030e06fa851c7670fa31f843e850a18caa174a367c6cf0fb6174a84fc60b02520aa23bac7750fda1d8a84ec50d00760d5a84dc0d301e942660e481a3099a1c243fe87aaa12f0d042d980d3082d425607a90938e321bbe3e986eea12301041b1508f822a17d409e861b0df61ed43f4508d8c7a124a3c7c07b013d037e1a3857d010e0f1206ec0df01ba06fa38fc78f0e3d422e1138ef68cfb3c3c1138ef48cf719ec346867ca113015c01347c583da09c48394725823a0afc0a64405898a101236bc6d70e491dbe3f687748d8f1b1c3b7478f8fda1f0a39dc6cf0f1d0dc629383708d971b2c3e247398d9e1cea390c7210fde1ce23bdc7ef0e411b4e369877aa10f1fb438f50858f621b9e3ea86e6a107048c0938026a10304940908026a0ff046c08c8026a0fb02b4063507b89820ec4202507986460cd283bc26901c2098283ac08f018141ce07085bf04c141c60d381af032541be0ae8161078d41b60d481b1032541ae8358e7f07b6400a835c3dd07b239ea834c6950d1a057c178506780a201540df435186760d42717d06720d200ac0178e2ea0d3419c6d780351b3d419e016803300723682832c1d50665) (q (ReplayFast.packedGroup 6 0x7543aa915ea4430be48c8c20f2321487e0ea820f05f218dc0ac915f05b61d343ab521d80f6486e2b98218a3cf0c448f3521983aa457a393c20f05f208dc393872b0e5a1d6c11e868120f147460af910a91bf47440b588df05e5485e0d8913705e548568529213a10a0312908c1170bf2068c3a28292a41f47a4062520d896e045486384cea3ff47fc0b2825ca41714642f85209809607ea903c05f027947fe0cb91ff04bd48162bd821ca40718cc33052018df61d128ffc5c709250fee1fd87858f0a1ec28fec15b01fa063a8fdc0e104b947de26690db0cbd477e20f8434a1e31abc87851d586920d1c24850b382be064208cc1af023604648b98259216547461dc8169092945061d891d08def1bdc0bd4783a2821e0a8e8c68d0d2212548cbc1b108091c1e3838180a2eb1be43845073809614a485b4b39807e027a59ac32b23a92c8e86d84cc961715f42024afb8c7a45d2563c6ff030129be0ea91d0937b1af426848df843208542be919683b729bc56390f7166a2c2c35b81db011226f40e991de91bb0de420341db94de2b1c0ed88df11ba2c2c0ca8b23189639e462382f915f6057c31f82f10d7619dc33c85bf20e6169489886090d512c8e4de80931646076c5378195158e163c8fb4ac796722c2c4de81d114de47448dd8b3494df26f40ed8a6f011e2b1c59c86bb16160c1473c80a50b1e3fec33c867b0c7e3c3c111842d1efe086c1f44ac7937a29bc0478ac7161547e684291c6a3ef19ec21983f2a3eb41e40c087050eb947ce05780c4958f26f40e291810eba1ba48e38ac6a3e346bc1aa51ef8f2a1eac26751ed8f6613320aec15b02ba009a8f5c113027947a6373870c8f031e843c051e782be44028f2c68f0d2e19e28f1c6b1060e46ca8f0c77f07f5477e35d81db158e466c17c8afb02be18fc88091dd8cf201ec2c38218a3a31adc8e851db8c061aa28ecc3a123af16641fd51d58c860bc42e1c5c30d51474e2cc823ca3a3459419a51cf8a9247363658714a3971c4c2da87b8a393191c1795181861246028e3c0ad0189471635784cca3870c2488c51c182a218d416d51bf8d8613428dec573042d46c635891b883b7076c8d891bb8d8645428dcd079236f19848dac7db0ead46ce0e88093233146c64de8b3503a60bdc8b38b0aa287083c16d47bf8f7e45063cc8440a1ef1af48a84b3180be031a595c63d164f05848ba4a1f899e450c09e4259813a04240c741db937a2b1c0568a6f1616071c18f83150c7e0cac04791b3166a1af425f82f711be23748cd80c50d021a0c37186e70e5a1dfc3ad87f1047a0cbc0f8820d143e2c8c0528b2b164e167c35484d11d2206940d481db09420bd42038a151662096429b908d2262108c3394b2b8c7e46c250fc2af1616071c191863f0d7a237c46e858f0ce613440d281a703b643dc50f8a1505561a7c30586090b5e2cac2ad811509f61c342bf83b7228146ce53782f703922c2c4de8ac7011e1adc8cd51b187f60e7c1d09197166146be38e876ca35b421426751ab8e5a1b8a8d4c1b70299469e31b83a1090d4696199914f0279468e84082aaa34302d41fe5119838e12a488c44978c92125a8cfc5f9022e11028cec11d0551466e0569199a0f245ac062425b8c86058c12d82f4a32f05ac24a51958dfe1c2a383c7070ff1464e1178e5ea32305648c7c63705b5463638180c4a31717743395189823a0aaa8c3c21905e9461635784a50b0643c28c1d16b20f146063589078a2ff058424a517d8a760e1a8bdc15f062d45e60a984a30c66121a8bbc7530fed45d61d88494a2e7075c081818ea2e305ac3248494a2df0d641f9516d841e08f28b5c6e90eb945a60ea91678d6e41e48b2c75d22c71ecc2675161a0f208e4395875aa2bf1adc83c515d8f661cca8adc6e7018d456603e80a6a2af060486b84cca2ab18f424a51538cfe41e237bc6ff0ded45460ec84d0a29f1bec3ae514d88aa0e1a8a5c599047d1c0e3738702a2071f4c36650f1899a439633090db8fb61eb2867c7db0cc143263de87aaa18f1b543d550bd80fe021c20250b78da21c3a85ac1a30f8142ce04d8026a153167c2d747e18c661f82852c6af214312a42665099822a2bb283ec0eb0b92098a83ac7db0cc5419601f90a495db12dc84c48058a0e42a2401c50f2141200686490c68fff071483a47fd80622bb23f9c63b21791fc619491028fdf0c8c872435786760d5a3f6c33b21b51f9e01d90f08fc312e48674371867a0dc23eac1e121651ed601d90b48f531ae485b424783ce091a19bc323066d08f6194823c875f0cfc1d747a383a241f21b9c33d06e50a56193829483f7078c0fd41f783c607da0fcc1e303f108fe194823e84770ca411d43ab867e0eaa16bc32505ad07be0f081ee849b079c126424983ce09223b0c32320c90cce191833286630c8c198432f86460cba1a9c33b06a510561a0841488230d0420844138682104a243c4b9090d0fee25e83fa8ebf1d843af47358ec21cd20d1c7b503451c163da87048f0f1ed43c347538f6a1e8a374c7b50dd11bee3da86fa80131d4c004471d8ea61c7236fc7530dbd1cfe3a9873e8da31ea436846e18f521b823c8c7a90f211e163ea87848e631f54398472b8faa1caa3ccc7e70f311dce3f387728fb71fcc3f847a18fe61e823a6c7f30e991ca63f987288f7b1ff43de46d58ffa) (ReplayFast.packedGroup 6 0x1b64282833d07964a4460983530eda1c746a68c990faa1b626a6cc99005e306a36cc6d91ae930062938546969b00e45a68c009a6f07bc8d78352867b32d4103833c9a4b2cec15a8b8299ff034c195832d250609942df8d9099fb11e42d9860f0ba132962748590991b0cac196821725160852607c6dd19fd0cf619e8c0f18cf319c28285031919319e69b85111949303e19e8cb51932303c69b803d252233f46a74c0f996a0cf49488c67193232ac65a9291067a3494293878b03de00bc6074d4986560cb407082649a2315c486a4cfd83de1c6c3b58cfd06a9332e01e8ccb03dd33fe026806499fb0e3c6124cdd807204d49254cd989e217c266bd1cd0a89332e38a86cb21f932ae01e8ca1a3e207ba64ac04d026a0192648c32b065a34f49398ce298cf319c6928391181d319e9488c13871a0e4c6094c6180f6087262bc76d188b1c743ea4c1786a61b1e94f876486e700bc3ea433d996a4a441b984fd0a2e147428d832d09be080c19584e1002a0874271801704ca305c02386c7067a32446a8822319951b1e6528d990446336219ec32b043a0cf46428cdd19b600bc6228cd70faa0dc692e8804867b149c19e81e506e232ac6548c450ace1ee462b8ca086e30e440178371044636721b8c1e50a4e0cf462287d50e261b1c3dc83710ad6159c1fa83c51ac5315e3eb8804988b16d42d9842119d1305e6138c031813088c604478ba39a151a36cc20719690dce65a832d06e614c41cd82030787002c1b1437386e631142378373188a0dcc65a92910db206f4353840708424a54236846707861e2c60b4c45a17242441b18029084230946008bfd1806308461187d501a605d484a4c41949629165228b52969b00bc0168c5686e732d494886a7037a101c1b9929507850dce1b986d9073632d4210842f08de4a542368467169a1e2e196878b1716291c5e98bd5169e1ad40e68745852a458c3a24b4d98d6358467f8d5a8f1735bc23e8d6886e70dcc36c8cb525220cac35381bd064206ac0d9832d217242441b1800b001a003c0148421252a080c0c784e909d614c410e83c704ca31142048c950f162d345bc8b6515a62d0c5d58a95174e045c0ac81c70b3202d494e8733047d1e2e0d581b3031e35346a4878b08fa2a925a6c36707222f1c6c5847d1b250dce36c8cb5252206ac0d9837308de42e4848929508b611ac0c78bcd17522f3c1038aa30f16127494b4a4585620ad45c743738db232d494881b9065a1a8c210842f085a114c5c48b4d148a0ac4103820506e51e2e620929b18cd0dce6868d0918c233f468883910a4e034c02685b306e51b6665a86d906c6424c3c5437386e61dc620a873b0ee1473e28291cf0fa9350e28781ee8f174a446a181bd0d4e101c623838b07361084217842d252a35d46b48c6f1ade360c86c852701a616cc2808d5508fa105c3c5929f8d96151a849d09319694a7625e80b5034526464c882b31325424e94886a7037a4a542038d6f07860f546aa4c2d81a2424a36cd29106560cb4005800d001e00a40218041040613a427585210a6208741328c2d0db2332c1108c90a53705d46a646d998de0cac10e86d918064a661108c088db30cac10e9295078e32541ea806d19421b6494bc3911b251b660f0804d067a0cac19682650db21b1c362837301a6034421b841f19d131462878d9a81171c4c38d86c50de2022c07a4c2d865608746288c4117fa30b46228391009a0f143ea83f50e261b1c1b84ccd8f221c6a36cc6d90126018a64acccd04423252622cc511856310461a8c4517fa30b4618833d03ce034402680750faa1b4438d52958d3a06cc949c421092533fe069820519fe4a3464a5291865a4a3e29d805904054a3601c813521250f0e19683c107864a2e274801504054a262b890cca50f1c740f7528582de49fa37dc7450df604ea941c32b065a4a0607585c904c949fe326831aa4fb145c1cd9090a4f70f9c1b15279865649b293bc32b237949d607991350ba149ce2df825ea4e3063c18a526f94ca298c17e8a70a4db01ec10a526b82ea03d2849c0f321261f52934c04d06e5499e01c80f324cb424c0f750fd871a149c87e5231807a48c2931cae714320ac457f526183de497e2e8925d8fa61c6292dc5b50ba149663388316a4af0c9431a87bca4ab2bfc17e8af0a4a71d043aa519983a246622e1c5c70b85494631a8660a3af02d48eb524f8bea0454220465b8cb61fdc3d984c8a49b020403b83ec87f7074c05783fb099d492e03290afa15e07ba86ec04b0062019486e8350a11306fc0729088a49317d408a86b3039e04ec37a86fb0f2a1fa4220861b06ca14fc1ce524782d6192424951f78d5e47da922d16b066d490e0a8863505b1490630482aca47f1abc24d84cca47b12641d09038a4771adc91b51f383a647ca91cc359086948de0e984cea3830c2c10791c0a46b04542fa843ea46709042e68282a46314441aa522f89362f52916d081004e094415450c180f607ac86051578392054c24e915681d30ad40744295856a044c2fb8294a45704a4229522989362822913c63321e1287e2fa861881d3044c50f40e581d203940df4ab7894a129c24c8ab6a31f054c8c7506ba0d63f9a50fc6b3039e287a46ec0b90b3e2372912c15f05e5488e04e835f07e547ae02f91eaa3fb09648fe8026961708642d08b0aa2bf))) (q (q (ReplayFast.packedGroup 6 0x12a45564c378986130406580d301a2313c61b85c9083d33b61a490de99cf13042628ce38ae20f02331c6af0cc533862fa81150d6a0adc19b87590df21e643f2813d19bf11041c8861a99ab19240b582f298ef1ac431991b8987b01648be4711861e442a363ca03245228121b7c6bb21590db616182aa86c303442da80f321c60932045c6c7069d010e6e6822f04421c44014836d1c4e0dbc115808b0b660d7c1b080410086003461e8c770de2426c6f5821d05ba36ca63bc50f0fba174c326859119c231dc6ff471180520db4713850f06de022c2d9835f06c2003411782210e2230f6117850f0b6605d461e80f50b221bc432687dd0ba51c466f88deb043a0b4412687370fae174c32685911c590dbe0458043001a088410c8db086db010c1b6408b8086022c1b6c0d31b6d022e021808b1b5e08bc6dd82210ae636c2045ce2719da37342878ce319ce337c27485630b660d7c1ae802900160d043c98711082a10dc1c38cd506de0db41b481ef01162e9c2d0840099ab0d7400584e9086e0e1c66f80291c1a33547094ced80523734674c50f250d32d603683d51969339e0f081e51baa15cc6df4ce38052337c1178dcb19aa374266fccdf0ae215f4670c22f044237b266fc57d0ae237541148dbe99ab01b4069817507aa11f407a86eb0ede1e241d68cc789b6105a65fc57318ed32463c8873c99031a7c2d74c7785ba0872632c1732135317631e848e98ab15cc2c84c4d8ae20f1261ec5b301a605d484d86eb0f12105c23d847d044238746f680d98afa0f1a034c34101b201a43624c318296050c0df4c2b8a52012c0fc4bfd8a52482236bc6d70e211ed629383910a911bce3c986f301e51dee305922a8e7300d40178da8890f1dec38a41f7993201c424381f70e72346401e851103de1c6c37887b518de034407a81771add1ed6288803d18ba33840f7871b0de22ff4626473985061ed439c909319c12ff60bb8cec8e73144401e87391902348c06881ef0e361bc407a81771b2d1ce663785b50a2200f419e832d01a21ce40f787130e361c6439b86f10fa6092c07985d1051204b430782cf19ed1ce606885b50a2200f439c81ee8f6b30c461d47398e261c6c38c87370de21f4c12687b50606174a0fbc487193201c439c81f7050230e438c87d30e361bc4288803d06560cb46378315062e05bc32680f501ee03440968cf519be285430785d483ef144401e8c2b0a2200f461c871b0ed6429c0fb8c77187a0f3488d8c6a83ef00f461c871b0de249e419581f7189a05bc5fe8314989b03d4069842319d130e62888c35807a07ba0fbc0d1007a0cf438987371a060a2412585b701a20cf40fb82470846083c66a4c2b867a30d46158c3901a20a240f787130e6e092c2db842318991ce664c84870a2200f40388c65186a30ac0688cbf18aa499439c4c659932121c0388c6518de339c6488cc698cb31bc6328ce7198f360c65fc0d11a29319693c8511007a07bc38d86f10ed6429c61e873901a232fc1118cf0987b31dc1ec8c7c8e7309d4195832d01ea03cc0b7812d1a61121e64c8071067a338c61e8c650e720a2467c848724f2331c69482231a7134c618c85e1059d34a60688c911a7a34562da916299230cac13a9258890f319401c8d15090e07bc2858d391a9e3672243cd1519c631940688039090d1ce601c80d10e4234f42118d311a6a16dc125873d0e721bc43c8871901ea43f40f7817708fa142c68a8d29223634e2390c50f0b6a07bc12587370e2507de648871303de1354269824b0e4207da648d0870e6e32428b1c0390a1e458c0f751f5a3021b543aa51f1838e47d28b1c32b0e361c6437887d301ea4a142e9511b8ce2366a87ec0db0b6e105a86ad29d0f8130c610f822d186249dc6295093843e49e465f4d9b8a320f946c8c5710b211fae3af87ea8e7f093439f87109b17073419b4d0d8d6a0cda684c47d082d32460fb8c2189b2092a5fec5ed063501c60388c9897f705bc05347c58d8a1baa2d8c1350726446a038c24100e21444287850b187a324469e8d3904de353c6ce8d14890f1c6c37880f502ee34d2038d2831b2216c4695803d00e2313461580d30f8a31542438c3903de1c6c37880f3026a2ff23e2c5b10f8901c69418c6f1842362c68680d317f600f40f78d0900e134369418d8b01a600f46cd84871a1a07bc684c71b0de203cc09a8c2499ff003c00e80a2984300f4941820919fe07bc38d86f10ed642746a4816f213603dc68481351841423e00a80a299ff00f467f81ef0e361bc43b580f5214e05bc6a4c3cb014933fe0658cfe8f8b17349418434890f0cac19685bf04d6097a038c1ef0b66034c1a0833d03c60c84389871b0e321e2437887d3082a105c84d80f30ba2174c2fa81150c66128c0a981c30d5a186c84787e900961d4c0d186c500e2121a2d8c32b065a35248fd84f104da16c461e8d150f8a367610f8cc68b6300f42d88d99a50e1f7a506c2b3056e2832401c4e309e216423e2c32b18c116c6196832b23f609b41348d490b621f1419e81f1041616a46c18d19100635f26c9c6150ba13646695803d0faa1c6c3b5833b0ffa306a6a8c3e52511353e1958d4d8ae6318265ac47d07590cf664c8cb5191a0cf462386d98442333a19ecc990db232d4646833d07ce35f41118cce9827018c88385468db335346958cb51932) (ReplayFast.packedGroup 6 0xd6c2f7851ea2eb45d409d5075a0ea1d5a96dc41908f14b6609482aaa5af38948298391205d3e461c78f90a5ab0c4433c52d3a0360e3c8174f8f9f123e3c1c78de8a583039c96047a18f421d5a383c1530e0e480a968c2dd05014b3e3a1929e946f28dc5bc82b7175d4b3616e831aa34b07348d252cb87d2028a964c16b05e93c6678c8f311e420f347a14c2b8a5230ac38fc71f0a8d494e35a81cd24a54b1e0e692c5a58a0cca95dcdcd25763c6a962c7eb0c354b0e02b844d070d4b0616f8262a57f17dc08990b49e0b1acc0e784ce9b2f002c6cb4dc39e063c146e152bd879e1fb2957c03f255d4aee1c78f24a4a70a5492983329e0b0e3c78252b9805a371a95bc2e304394ac60ea92b0a56b038413052b3a25243143b052b18d6e45943b05107a20e018a957c18d021e007404f52ad81ca107a78cd2ad1e3a0f4c78c52ad879e0f64797511da23a133a955c07b01454aa63e280f4a4f716d4068824c8e7f0d0439f46cd83ce1b322d8c5030b61484625d9210a41b073c90651498aea45226c9c5011b25489e24d9226985b00e46164ccb8a06332a8f5c1cb23d5237e32488de8233069c08c519b83a2466a932d27b24c9219e0e48866a3d312748f44daf806e36ba1b7c32b06dd31960198c649a6300dc698529d86524a728ecc0b523b1469e0ac91a6a51307448e35243824a4a221b6c11d06d91ce601e8738a3030c0c92150a5838e46023fec1c921490cee19d87fc8ec31adc3b052a7862e4a9618f92a382be0bd263ac50318e9456602083e322b14a8628b9090a53f17dc1494785899a1e141fe529b82c2124a94bc05707054a560d781a7031d4a462ba83c8a517014c0df528983fa0aaa943d287251249ec1c89018a51349947025287a50e49947005287a4f6403a942c0d119754a0e29481f8a4f70e4c1c7902ca4cb388c1c68e0ea4c3170c1315259839a04ea433c49d09992196432886709f5492e0e381d1039a26327f9c7a50f193f8e7f183d9079e3fca7f1cfe707a63f8a915c5a109f548a61d8914109a206940d484950d3210128f7c6910d3219ca8f4c153039206028e9c2b30562295a8abc6b3143d44d601c9092a12b1acc0e791ef2469316e13a8c5a949b126c5264d4788fa3562684c0d31a1133ae06980d119d516f626184c10b7a107a66ec0d324cd331e2df85f0997700e484a81ee97ef2fdc2168d2e996b063488a4ca3a1da03d23caca1f0f2a1f8a650c6b322ad322e651817719152fde5fb838d0a0610c4639803b06aa1db438e81ef1939325623e8cc71969001e2b2800698c70074007809e98bf0d640514c07805a32525fbc4c3098a32e48968d4697eb1414946800319b91efe3c581ee8eeb063459c4541807207ba079c5270a5215046318c0701e614962178c7281e7149c2948bf718be15046318bf50a4a148c26984d9096a00b43ba81ef0e261c6c38c87890de21f4c0798421197503ce069841501e6105c2e885d3022a184c31987be981b05dc32b909297ef15042168c628a83150401d84d3181a0d543b6871d22692fd626184c517ee44b45fa45418a4e14a42698c730eea10c401e8c5f1942134c26c854124c146e636d86eca2fb00e407951638d4a1a4c2d747678ece352e3e885849977130c2628cbb225a352a89ac1ef0ee9305626984d91b25301e26184c5182a44b46034775898613143ba50df80f608626b3c18d18d935762188c729a83146c020927a9a03130426283e321b1334e2c083e8997b098417a4cb388fa3402658c10b01491cfe06d85b70e7d0c7618e8c9c992716cc2e84c83803a043a18ec31d1b5208846694c7981b6093263ac3930fd931b6139831e981b0e4c60f47758a52149c641912d19251c3e0ea86b7066e431489446d3a3d2031a1e1c4c3098a0f0c1c1431d98e610bc6b9831d1af21094697833b0a0600dc1ed86d30e1e35746b385b3214e1d8c3ba87b903c2325a3bac4c3098a14a42938cb3225a3502387cd790a061c3c1ed8037196a1dd485346d3884a1b4c6b6470f884a35b2369cd59063a361c26d8d731a5e0f6c01b8d790a06429c3b1878908fa105c20880030ed21f4c04485d10a06429c3b686df0c2a1b4c0968149181a0e4c03246d38c2a183c25f84c308f20fac25f84c117a64924523400788fa0cfc65a87790da61cec3878007082d318e26184c50a52149c658912d1a4d1b3619f90e301b61b3262fc4c3098a32f48968d52863b10c486f8c7f1af20c743898c59006a1f5262dc671063d0c7618e8c630456316218ec7890a3202240d681b5031e31b463c8671063a09bc62c8c5f0442316c62a83eb084e31d4871c47d21f90c7633887890ede0c742118c7508fa32d487e856b18be0b7462d50df845e3162856c5bf01c209c413150938b66348c84d46cd8e761b3270ec115039e1abc8a284cc9be3073c6f6c13b0df21ebc2674deb8c1e11e21d3c56507a611f41d34dcb8d9e1da2652c4df194936c65908a69093a2c7a6d7c3d1214d36a626084c5010e15f41e44d9d8b7e098a6cbc015013d353e8da865c9a7b130c2608cec9a730b7418a4d35893a291a698c3db214d34a62f686769a4744d42e94d15862633e2528c2a90556094c0ff84fa8d8f1b1c68a8a510952295268ac49d0946296267cc10b032133de05a91d297a3130c2608bcd09362f4267acced086933c626184c10936)) (q (ReplayFast.packedGroup 6 0x31a903c1cb240d4f2e35c86728907166419484b90eb21d743aa8799253a1ef4241843ea793007c1e34cdb8442336a9e3c18f011207da9e2c30d24494f0e083809d03294f062b883c8a6870e049a193bf8a6e1aa29dec20502994e8e0e89078847f16648eb93a3047d4eee92280c4a77304740a653b7841205329dacaff060e2c628c1d18301914ece0818190a763089c78953af87024eb61c3805308094eae0e2830b011e1c1a9d4c6990d1a16ba2acc5510ab202a29d3c5ed0cf5459635a855783aa45922a7c5570a9e02a29d2ccf723ae4e8e3c38732a6a3154c2ad80a881ef2fdc6bc40f18a223372000c0f7000203c2540ca8126a14e865d184a3173944d62879134a3df1acc8f7535d83964d72364c2b50d9146862cc91a084a71814129441b8c82106a9cfc63d22fd4b6630592d8a3a30c448e85089868a42229cec27b0ce20a029cdcfd91ce60f747e25399845e3bba9cbc6b309994e562c290a3069d4e4e7398f7504423c1a9c8c3db1ce539fe9c78e7ea70f02d404b87269de7464c9c38e9504423ce272ece5d045e08a47794e5d9cba088c71f538fa71e08c4113822d1c714e3e9be8e3d0446396a9bec22f26f94e367898e7d04423e0a8a7c13d229e0cba746c3cd1d194e2e1108f7e9a6f144401e8d369c6f38dc1128ee2813305d407a800501314e2601d803d1d4d029e03e83e5014d4e0e9c1937ea053411c81483911c3d4e1e8c98f9ca70b10842e553839dde08a471d5193a706088c8c953839c8208a477a53818a0a0e440268dfea6ff3c2c73a82211ef14df611482311de14dee114822f1de945160e7914499c3073467053798456087c7244da3843e368a3e2d12f189901ae03581e50f893d262868f48852f0a1414b8282a5e316d42e950b18b66174a803cfc51bea0e4c7eb4f85a5e237a27b9cdf91ff20e4c7f24dff805e42c40f746cd80ea1b3263ac50b03dd315e6ff90071e2a3fac0188c5718e93c0e7b982231e0529f653e8a8505fe2d62502ca051f094dde15b8a48a6eb1d2c91052bb9f1e4b4c11192ba94fb0c1417c8a7ca673071c4cd52fb820a444a921d2fb08f1463e107918e9f0b490c99c4e7f9cfe3e141108f14a6e73a547fd82251f394dc617f8b5aa6df17d496251d38022007c0534b558bda19ca512c20f19ed23f68e98b55056e289242ac85511f9469628781752269288e15982b71445215642a82b7234945968b290c2a6db0c4c0858284a6d7083c967c7970e5208da380c7990e01294615e930f14a1442e89192cf22154da65b68b75841e2b6a21dc5f50875281692181cd038e2812540cb7505fa0c245404b7596ea0bec55d5177893e45da242c63302a6128c2424b55a3a62d5247ec8fd10e14476359911d22ad4d9e0b09172a6cb12ac4f351778d620bf48d3917724a14d8e1d08e8ca41b054c9065361809e07ea9afc10b0329428635690a0a6ab12ec2fa90b4a3df1ad49aa518ba3de462c89047eb8fd6287a9aec1cd0386267a5aec63316b92a3624d8a8ca6b707542675359831607724c7c1db136a0adc4c75321a656114a4e8c101221926fe127932105e1266e2fb82b3258926464cd8991056e0ad44df499b93a2266c15889c4a6af06942684c798b6a31e28c5c6990d22462a42ad1a5056621529aac6ad174523f649a82b111f94d4e35a8332a6a32a3c5af830317454d3e24e8b8aa69b4d3455582fd14fd4d3695982fb16e14d2e17e8a7ca69314cc1c452c58d6a4b12963c6b5258d490e0ea81c9039e27f2916d24324594d1e58c8b1709362c529a2ca6b14da126c53853438a660e029a0ca93093a2e7a99fca3f056e2f025dbc2b7176d4cf608a811316894cee46581db056e214a99cca3103862a3a99bc2b714314cd625584a317a54cce2ba83c4a66301e403b81bea65f010404f532d8016003405d532b80a60e12994c57704314c9e1ce846307114c9604181be81f341fc07c8026a21f0404163910ea647093c3889321835e0aa298fc00b002a029a971c5ed25c54c760f581ed12564b244814cdf856e337a98dc4a509362c7a576c49d02a62bb298cc349248e25fa98bc577042d4c563ce875ca34b216c15a88ea81f303e40a64253857e094a66fc1150bea073435a83090fde46943ac87990fca337a967c16704311c269678708a62700fc087531182be0c3412782f0a61f07a40f682a6a61b1a643488676a457168c915530b80260084053441b88364a6a813c1ed0692172427d425384a64672806ce0d204e0e4c80653058d5e4c12984c0bb037d4c1e0e4899ea60b12942645303a34e1e063c091d887fb02d408b83fca0eb1ab418381cd20ea4bfa980c11523491c2e3a6870a85af18d416b52ff860e0adc3f743fd86ce17e41fe52fd81a632ea97dc42108a547be2f591eea5f30af497952f785ba085a97ac6b3099d45168a284caa5e7093c84f52f19f360e4c7c44b2382520ab2331cb230cc54bbe0488e90a5db045c21f47839b563a4c1c98e8287fb1e0c1fe52b389520c2495952eb81de10d2974c24f0e211b6e0d782ac8d93044c94f406380c61b6c36452e78d661d12972c3670bea11023a2c1cf0e891bde0e186f702754b8e1898676a36b1fbc8da9202a15f373478d83931e6d01868578060a5c3149c8e752df807a429a883c04d220e3002969d2d31c49037606e812a8c3717dc15a861aa5bb) (ReplayFast.packedGroup 6 0xca445f518d84320bb2198c6b10661426631986b10cbd36be04791f0927306d4354493588d2236a498c601054d24b63b787631b5d24a60af82ec875f00243be83ae924b13dc27284690be124863749288920b093c15382a50d2e507a475c18d013d232e28492bc916314ac9b0488983a61adc26787b70ebe1ec437387ab0e5a20c4a3286b7004213cc1a1834504324e8c44488b9127a22c49444889804213cc10c8343068a47cc44488b1844a3e3a444c8b3044a33da42dc9010ef625ca418c345068615841ce46fd89324c0a048c0911272006c009802500421bf443087fb8b1e518a37ec3cb012224e462e892d28ca216c49293631261196e0e980c48123196c37e89310122222424d94508cb7196c2c086fd12621abc458946101121fec418465b8dfa24c4357809111122484a20892d0936196c048888906860d242e684350216232a42dc34728ca48f449247fb815a1f860e98781a426133237ec09123762222048c92111620ca40488781126a23ac35687e110b624c437e89050ff61d348e04905897212f4496922912491bf61a48347120a125c49684a302a624843c089350d5a23ac45883290fc212e43de86fd27ba20c2490c347069218d4a24485b8fc21e0449a86ad11d622c41948347069212dc0e484a9099a1eac3d987c124ae51223f0c8b1068a0d1c2c98599080224923c0c7e108d224c43578781125a116449488b106522bb408a847110b51f8645880ad10611e0622c892908d224c425486af11620ca41a283470692125c482848f23aa054434c81b10812249405a84712132216a048c83106920d1ca3289250f02125c48288b1016a248425581c5012246323c0c92d124212ac45883a10f021f82985d30b07ad51961a283472885369ea2a8da71145518e1a1834707d151861a1834707e20f5c490545f8e0647a2a2ec3450692044c08a945b91f651663bd896ea8af0d0c1a29286879f0f3c81c4da7930e12744bf4da39b4e368c6d04c5d868e0d2462e5455a8aa128c2548976a8ab226c24d8896a31b4634048942491d70d141a485f70bea23ac3bd8928a18f431c2655453821610d2a28d4411259513e127827ca89b46ec010834300260d1ca25c09f07d54d8e49088310042004c1a390f70d7a2224050892d01224d8aa24c9050c66125c4965447835e069c0c85445868a0d1c201508ba0063e041118f109f433e848458f429f43087c1168fa0a18b1adc91d90c527a5510e2cf8400a88305848ea543fa3e646ac67b42718e2218fc13886769d0b093c7424d9d9b3a41f4073908ca5a34b44142543d888a10d2a1dc6691949494617e9250a873122c21a4785839e1e122b6c56d0ade1aa23c2c0b50b321e12984d331261150de18289aaa86b3f941ed8e7899b3138466c43bf816e0efaa19c18d262550c61c484e9079134461f28d10a85f16d4126542d806e50ae2818529182d0efe1df8404995714446554ca380760f6c6518352a693167c9a45429a7163c3a97ac1d325e944f689e80009647182c59154278a76081484f82028afb021c2be8218981f303c38d518383a20c140479182a84b054418181808e0f128c3835423813e3bca9f6c215016e4fb2a10c5e10ce5476e26191daa4eb170c13241998b66034c93a40c985be0992061c0c303320322a0fc1af05e150763588153094647c216cc68505b14fee1f293faa64b085403f932490c3248448f802690bf218442f8026a837076c15b8a1a9fc73f8c7fd53ef81b64fba2aec571078d15562aa855d09f5037606e81bea83313d42738590a82f08c471d4b71860e0be45b84f498a063d22790c3dd1e713a1630082a89cbb39747c68f2104423a12a0ac5290a8d504e195832d04d209724ccc1cd03a22662a08c6b327a10ff62cc83fca1630d3c89d8d929b33143c6cc90b08cc71abc33145e58b66105a2ecc5e50bb213eaa07c58f0b5d5036297838082cb05a40b2540b8ce216423fcc7f90cb9502632084fb07761252a02c16b0c920bc23fcc7f90ebe41e28dbc3470a3250120b2c165004d0cce8db8332a7934f2427d51558802100c34f81b708a5125e0b584968d7b1af49ab91548c83190432284faa80f167c2024d318a1a34c2301c52d0c0613eaa02c57109f5500e2d286a88f231e443ee4075897a12e403a856b075d50062cf93ff8d7e16ba9fec3ff2655029e01f80a6a7f701f49fcc03f01454fde1f2807d01452ece25e84bb096e2ecc2338bde875312f425c83a8882316cc25c84bb08213fce25c84bb0b6612b47f98410895b12e425b865309594fd603b807d08090ea603683a8882712e425d80d308254fce1f380a4a7e31b0c85440a7831a029a9f7c5b704950eb62b283aca17b167c85e921a847f02d411f4709819e03340688708a7db4c5c10d8404a7d70cb430086a881b3021c06c53e580b24f929f4c3130cf517fe2ff862ea7cf1b0c2cf84d10352101a833c011003e028a7c8d06704053e2e1c98f909f0f3e1c7c583911bc94f9629d8384a40b0b9490253e38b86097a2e2c5c50b821aa29f0c6030d52171422953df8b7616e435447eb83a21ad43f58336a7bb0714185808f03014f6e31f82f4a7b34334323857d05e54f5e0e893d5860e41e29e9c1d105f241e28a5c0b52295155e35b8556a7a31d743d99236a79f17f42fd84faa79b0cdc0cf87590df2481a922c1d1248a)))) (q (q (ReplayFast.packedGroup 6 0xd141a4877b11f60ad40898c5d12ee210c0e5840f0dea47ac22b8946881f210c26484b923e21d0436a87e3253e056412091d1122904e60318c5d068a0d1c207846b027225dc3fd946512aa258c1d0902506ce11bc4a3413980420d0c0098347101a512c031840f08fe1acc3f492370f6e1d7c04890c52432231c17b8138901b1acc3f492370f6e1d7c3d886e7081e018c0108013014611fc409880d0206065417b92190121204e0e9808f238e229a406c063081e11fc43e427f8d6648dc3db875f0bda041404890c521860acc90c82af05ee0c1413f8885049e22023f4c063081e209423fc343069217b40828434881f018c23f840f101a21b44268819011e206462e8869109a1fa43d886e70392471c428480d881e11fc426806318ba21a4012801b0042004ca26885f0942206405092ee8fd31acc43347e3913647c4421815309921b52207c40f0df21d649b180910d6a362a207c063081e17b408a834306924d8c04892eb24b11a1619283291159103e34288db2676103a342c467119a2094342879ba8ca234223fc06302fa214c99d806302fa103c87b88da881f04541a183490d66073c88e8ded0b9a4baa0bec343069217b4a2941398d760084009863f0cee19e4218858f01460652031c06311c613dc27280630be204e4048933b03b6214c0e692ff0eb21d7437c87b3081e236c1a18349086a1154077817d11a5103e894849b2566235ca20887c82fb045492c4139a6c20244031846b0272510446d911910f904e627b84e500c617c41a183490272369c08184348273449446d406380c611ac09c817d14de02421b4c6af27a24f5a1a6c9432882222a0bec13910962224048413988fe226c4c3830b00c611fc44d8983020a0da409c8091038e266c0be41398352024442183691136261c3568347069251144b18139122a125c6d3897702a636ba09cc45b12de12ec1a686ad020a0d0c1a486350272185c2e6843486d3261c356946512c60da4048889b068e0d2424b8da712ee054c6d7884286d314fc2378947122a261c31a86ad020a0d0c1a28349086a116c2e6896f09760d9c20781a523aa0da46d3897706d60e4c808447f930e260c3568063020a0d0c1a481d7288225dc25c8633086a1734207946512c5103e048834d02721864159817d8e4a23ea09cc34d23e21f8c40987bc80c7018c09c817d1136103ca208976881f018c0be840f0122210c264895523c6261a207c06302fa21b44c1813911364d8c25c834d0216261c356945d23e20d0c1a484350b9a103c42184c903961e6c22b896f0c321fa43ce81a308fe48d23cdc84310da0d1c1a4894700be386423e8e1e881f0d0c1a383e90b0241d4048434d868a0d242fa85f728b505f609c834d02f9103618690b2874b12ec25c896a86d70d141a48e1308fa38421b4c343068a0d1c806434d869a46ec40e434d88ce0d348dd884c869b519419c8343068a0d1c1a484550f3622444ae880d127a5134a20810b00be25344af849f1c3638a47098db91c120e941d1840f081a0da41b5803b069a42da3cdc79b2376222a3cdc34500be1e6c1b38e0e8f3711548dd88928d0b017c05781cb022a4b948ad879a82fb04e48dd88a28273018c0b7817d130e513409c895a82fb018c0be886d1306210c264868528ca258c409c599117d1a1635681c328ba47c41a2834706921a144bb91d5091e053c0d786970c62114c9aa896e8d0b1ab40e1945d23e20d141a484b90c66054c0d192bf0f8223ec2fa9458899302b445f417d82de0084009809f02fa13942798343068e13241f58590899311542338343068e0fc4012801b0042004c4ab885f1276253c66f809082fb05bc09cc3cb09ca13cc1a183470b224c2a031c063027212a435781c9099a1edc3af90a5012104e62648343069204e4a29884c827313241a183490272514c44f413982721be43d78f04827313241a18345069204e43bd936328a6073c1a1834911260454975813a827321540e78343069210d4077810b0276044c440406390ea216c4c586b3039e204c26484c7096e0ce41a18345069210d4077810b11463c143d787ad0df21e6437f90990d0a43540be8879027604e415a802b1202230c3bd832912e611e45769235071602c405680b3081e018a42dc34506920454089885a90f342641a28347069225fc98c91d5091e246c0d781b10d2e18c434c832508a610244b9896910f2230a86ac8a306860d1c25383eb12b51a164519099039e0224342817ca133053c0a991d512fd1a1604488a3098e12746d3931923aa246c0a782ff02f513262e684c910ea262c3598685246e212a342c7af0fca4d8c3598345069218648ab85f710b51326264868490f304542fa89508d0b173434286af098e12dc1a28347069212a4a2a884d113e125c8ea848f039e22140a781af03621a5c3188699064a10242298891112604542fa887912a3166486a468581220d1c1a481d5060e44a48fb87ad0f6e18c431987db0ebe123c84c8868899317343578343068e5104264849b12a225ec43481cf01220c1c97f82b70eb21d5c3f287db07d218642c086850cb9132635784c928821abc3d687b70fb61d7ca0f81cf0122426618392ff213225eaa0fd44110d218cc9b0865ea6c70adc0484951893612944a85361860e0242981c55f04154af635b86b1130d484e184941ca3e3) (q (ReplayFast.packedGroup 6 0x13da369d3db06291b0635d940e8d0b02248cc46238216063a2dbc1ed03d64a8a2b5c2f9060a220a295c9370602240a27bc83f02d620aa19cc2fd2745084e27b88af103e074410991671179084e2b588b5103e024c311852b101607b40ef81e903d61b0c19c864d0b6e19c47208e5f1cd6394474b84d10b52143c2da81a51d26174c9ed85290fae22ac10987b88b6f188c2db4627a8323bca311d0670ad70ce42b581eb0b1e3bca2dbc1eb1de50ce62db88bd118222bc35884f7067241e43ae87b3246e207a2dbd1bb10ee2304295831b02d622ec45784f70d62054c2518daf103d15ae008801f013e14ac2db88af103e022427b88c10c461ac49eb875d0dd246ec45e91f3116e15ac83d4339915e07340ea8339109d188e46088bb115e022427b8623283a21da311c8bb115e13dc8dd88bd0c37126c89245b786262292295c01f002214ac04f84f703d650a427b8e788a5714ac27b881f0b6e163c45a9067012639e22dbc4f703d616dc7878619a71639e22dbc8af11821ac440f93d70eba1ba42959419237622f42d284f701120f948f988b7080a15ae05591988a5713dc78784f70a56088c7fd452b83d63dfc27bc8af05f20c1c45588c109da2292279c63523610b66085828285270b64149433988d622f20b5c16b067113b60f681eb061e448a272c1c92141125e0e1918109521d443d991c4890f17dc08986f90e861f9409d86c90c3203bc919447f82b218dc16d82370e561d3a207c4451879102617882ed0af6437a1d2c61d0c461aa21b5c4d70ecd0da65e18a9d09462eea1a6c5a907ad0d26176864a868f412c2db8fb4868b39e47fb81751d750d0e0e481c7038a273a19cc1ed03d6192417a4137838e071441740918952198200dd24b065d004e0488831003604dc009401b8036155a009c36b0025006e00d813780260d0c1a2855f250d006e00d883110ba11c400941318bd2013e35f84f680430be48b3401b90620da41a283490d0a006c3bd81310042242441988b3127e0d340e580ad09760454369402182620d141a4801b050e00841b484f3043a004c19c8343068e515c3138207026e376c7038e011c0637946e38e0b03c6013c29581fb0b6615ac28786d6826f0d1409b8e171bae37841d288b0826f004c30783450692143409b85d109b216cc6ef8e111b9e013c0fd83a5890e30e209bc7d70fbe421c38e8c351b7a22c46e441318262208402f88b282630e94098805f00420da4279821d105a083c1038343068a3e2c7c34131874a07c40988137068a0d2400d877b06d21a144848833127e02b425d834d03461ccc107823a869b05640a8834c874b004c157930286d711a44a3401b81220da434282b111ce006c41488a906d61e8c0e680130dc61b9c3d8923b11f6117c47984bb022a1b540ac815111ee5104440436981220ac41b48829115213b447d86b71062006c91b90850f450da61b4882500260abc048847f08d2004c1278e85035e18049918349068e125c1d2897f12ee103c6d38897061244921d2c0130c024c8c1278e85035e04441a48347092e0d143bd83a5039a10244c3840f0992226a207c02109e61392204c0130c024c8c95e935b0026093c74281af0f6e1d7c01084f304320bb417b921886d3102423f8091055e103c009824f126207c4300932309da4af430d92370f561cb48a583691185186e009860126464af4127893103e222fc4c3914b0e5a1d549eb44ed88d2004a207c013114e103c35b8934881f004c1a48347092e0d143bd83a511a6045446b860109da054c43e861b19ee1ccc3d9840e8c3708348f388e30c360da446d461b80261b0449284f78abe18ba276c1cd0646004c36a87ab081f48dc49a440988fe0244157879b002600841a283471d0a093c0d781b709da103c20444ed8026093c74281af022218049918349068e125c1a2877b074a073401084f312be25a4264889109cb0c348c644c98646054c8fa447f81220ac4157836b099202ac009802109e60d141a380ad015e229c45c8e85049e11fa264c0ab288a208405a883888ff06bc2048699230d103e34c932905e90dae45480ad105109fe056919527b905f631f931082731a5c33b40e98b321f02031d3791c6d00960e992f5012647e2009c091004a004c031946512c9018e0098847015e018c09c898280c7004c42380e910e2018c62e897b068a0d1c22a846712e2252402f836706d6383209cc323002603a4438806318ba25ec1a283490d6e4ac442a933b0ef605f44b8920d113d03a6048801308d6260c35b935b0f6e1d7c0ea9079004b004c031830503b605f444f40138026116c264840f0272018c41e88d302fa09fa00dc8ed00be20a2009c4e508ae018c3fd834509ca0d1c1a491550ef613242078c5d01d214fc35980250036008400984ed0f5e1eac3f2877f09ee11fc434886310be4764428447f868e186c47b882911e223bc02f847e89ef217430d88ec81d313241a284e5068e0d248aa80630ff61dec20786b318ba0d0c27692870f5e1eac42e894311da24f449d87e50efe0ad42fb87450c3603a48ec86190a0230aa276cf0525ea2062272c4c9081e04e40318c5d12d60d1c3fd9465129e48f44ae44c98272018c62e84f709ca13cc276834708d611544b58467127e2194a32883d289a257402f894f08ff0e8470c440f8272018c4b7845b10da) (ReplayFast.packedGroup 6 0x221c49b892b038a023c0a984a3018a1c0c9ee47a383d6464c04882f704260744449882d02a622844058c770eba12043d14893842602b404882f712fa2254448c6b110f920b60e882130b3212f404882f70652139c27a889111421ac440586330eba1d5494e872d0f7a044467b85f305222154416489183a2084c056809105ee0ca40f681e903d6023c43e92131cbe483c7358e510d6a0a3c4c488331059222e18f8090911306cc0d593c6910b026c1dc83ea9103015c945487f89464eaa43ec08f233121e60ae818e874302bc0e8809323660e84062868123c21b8a43bc0b9004d21d6182912490e305843db486d8d62160c18391b490d301f402083e30145105e069841690cf2afc57f8b0315ca0ff4582469194ba29cc54483fd1515155634f86910c5d15363f984fa8a97107401344d38a9a134c2a545338a664efa009c0130aa9176600985d890cb004c9e4486380265022320c0130c81180e009860282cb004c0b2415d8026057242fc01326a1153e009854e90bb004c9e7485b8026468a2acc0130ab121560098a5090a7004c8c54851802648b207cc01301f1213e009922a909b004c8fe484b8026430208cc0130231211e00991309087004c89040a9802602a241ec013210120e6009907e8e87004c84140278026009a27dc01309f50a4e3ac87550e861d2c149483383da07a41608930906307b40f482bf223d20b604882f70426083c4728831061a05ac43f88f5105a23a2418c09111ca0c3c47f482d838e128c909822918ed20a60e6914e904b07ac9c1482191b2126c46a481f806e0d42404c5e905011dfe109891d0efe25123fdc5a50b561d7a3bfd21f12811d7e0d989388e8b074419b43398d620ce2198c30706611cfe02c94268e4318f433946db8d6e4d6a064c0e70191178e2888f488b4314142a0456b83aa26621dfc5a1077d14ae0709412813300cc04c44f9856e4b1a243c327242110ae0e190a0875f0ad48f542d98562494a108c1eb0b523bca0f9c5090b0902461098211041e07ac7bf821105f20b6404886bb042610ac49788c9075e24cc0f980251256247c2c790d083e7232404881f30b1e4e9a0f9c0130422056423d821305b2083c215892f03a612dc056832909f207b427384f503d213bc0f5891f2792126437e892303e62c8c47490670126018c907828f1cad07ce2cf8159085607cc24381d70206465c0c84487924e24bc25b82130652216408a90c68857024487b81f285b3084417c882e842307b40f580912246084448b83af118908460f681eb0122448c16c88570422231216cc1f303da07ac048912305b21acc87b891285b3121c0f681eb0122448c415842b05b22392243c1ed03d6024489182b712050b660f681eb0122448c0f48b23121e07cc46289030fd6173416c442b83da07ac04891231056072c15a8903066e1d6424388c4875f02440f685e3059209f216dc2b5090e1eba108c1f303da04043fd41f59206054444341f383e6007c00881f50422088404f8e7884233c3c0fac1ed03d602448918213041e220c182890283e707b40f58091224607d40f9890283eb007c008809f03e6221c0f582ff1042396a0f9c1ed03d60244891856b1efd024610981ed003e077c0f5801103ea0844048852b08561b6c04f938f0ebe09fc39f874508f61ac4405820f0efe18d43aa87571eda3bc472d872d0e961f6c01a8cf723820b6c32e8809111e067406b81570e420ec411e81f31efa16541d7475f8022007c215809f0db608440fa821303d61d7c1078e5b103e221c410c08f105d207e109820f10161d54396874b19ee48848e088952452223a3afc211085602440fa8213120620ac3af86b123351d1644184a912251cfe44384a9125d1b6e215821103d6474c3a2442b842607ac108842b04221cfc36d82130122240c0fa86b10a5608448dd8913066a1f8c3ae87550dd21cb4415881d20da41ec4868cf723e60884787481d842602248cd473f83ea024448186b10422084c0f5937d233620aa36dd4191ff514ae1088ff68857083c7bf427f8a5612a4215409184fe07d435881ed03d60bb40d282ef0d1a18c40af816b0422007c008809f10164e3c3ab87db0cc21344048852b912a126c44c40918cc20244215c4a312e909fe0f681eb05da053c0af86db02d608440fa82130652007c0f48011125623a444384b9094620bc04f8137011e09fc726828f1cd108460fa81ed03d60c1c185852b1252221a0fac1ed03d624dc0fa82f9060a246449488a083eb24dc0fa82af11c20af416382c911fe21cc4c481cd0d6a4d4c243875883eb23840f68213103a083c108827d0bd207b413e827b123210ac36d88ff126e084c0ef81e913120acc2198fa31e023d547de8fb903ea144439f481d926e07b40f481eb1ea23db47b8828911fe1fa488f8989056e21ca40cc8e50fd2245a409c6310c6618d498e480da4324e8c42042918eaa1cb43ae8329015a07443f882910345202e35893a3214a206a3fdc2c704f51fa60f681e9058a24c23f1c919093624423dbc1d727651e8e3c391d68db707b40f481eb05de0bb434b86da8f373d4477282231eb51dfe10981e903d6083c1808f508ecf09f4218827a8ebf220c047882a8e9f1e1c8d04745a83239fa010c1d500411d067bf82231e1d1cae15e82a48deb413c79a86d784463e6236ad25118ee))) (q (q (ReplayFast.packedGroup 6 0x25f4450808f126e024417b86e50dce1bfc3ad91e92746261435a8469131103060468213015a04dc10780c702a2055c0ac8155114225f449b80c10dc61b9c396875b046708f434093d28183024449b8213041e205405682f703be167c8dd898524321d543ab872d0e5208ec13f8727018208cc017804b078909fe044809312b20ec431340c78426083c05681eb04223344109832903da07a40d18111018e1cac47f40c783d207ac063811305160a3c43982c71e9d0846109820f01220bdc399875102ff08f43439142818f024417b8213065207b40f481eb05aa3d343a881a302260a3443982c71ed50236046864d026e031c41a817f20ce12020bfc0c7106a20bc358809105ee210440684a503aa1d5c3ed85830da9031e411882f026e167c3268091018e02240bf8211107e05ac1d886270635084604882f70c3621020bfc823105e1ac409b809105ee07b48dd92290d86206c405883f038e1d743ab86330946054c38287db02fe03bc2c940c7905e04dc0638841237648a440d9213107d031e41781370b3e024417b82130d5e0cd40ea875d0eae1ecc39487db018e084442286bf0abe42a42c082370daa083c24d84f6842304dc04882f7003213bc89284e50936206c19c883e818f084c411882f066a1d5c394875d0f6604dc04882f708da21142378359102e10ac40d9125061a126c415883f041e0ec46698236811b11cc32681370122139c148808d063605ac13f408d812202340b5830d104102362cf809105ee084c06382110b2a20444978913011a0744358907922821d549ba89748b2b167c06382110122193417b86af03a6126c2ca892b0fc6203c83c808d0d7e50444bc45958ac2167c04882f704260ec48a08161164e124420090e70b5e102c1b2846d0b020d641f580890b2a240c4938933041e4b3c21d459581220bdc40e4211803213bc19c8596818f024432683170b3e0e2c2ca86b103a2024417b90790eba1ba43d98213015a07a48cd80c70112017c108820b058e0b2443592f510dd189e20281b10352188a2cac01909de24bc24d892b06730ec40b0849108320e1c200429189ce11cc32681370122084c0f58595067205ac1d89141164e0c5c31882911206083c7cc429188e604dc04882f703da0744358907923621d5c2c087db07de42a432f82910412173414043398426024417b862706722324409892f12560c34357890302b2450c8f687508c4f024417b8627224a25d2313c1d10d62024417b8c7701220bdc10981eb26f6466a2cbc77f120d1656273809105ee1654443912511311656048864d063605ac3818213015a024417b889089cf139c09b45938cbe19842e685812152082414044e7803213bc9f3846722991206a0c809109ce007c27a80110d8642a42b0836307ae0f1c0b591bb063511ce32681eb20ce189a22fc08f24290f16368871b18e90e8625291248673074c0e5892f08d62162148c091003e00444754235880211cc22f8386811b084c10780ad06721d54396823d0b2a165c2c9809105ee1d2c16b87570fb61ca431a86b103a2077c2b085af0b021c9c11a865d011a143c8e58d42839311ac439413784260f1405681c9052204dc04882f7003e07ac00883a10902221c44186b7224a46cc0b5827f111a22842c794228903074c04882f70426120404791c70dce1ec43ad87fd243224dc481863f26390e8610980ad01220bdc4b08913113224bc0b5887d12ea1aac35886b5074226144c089530c7e163ca1045b78dfe4f72240c1d301220bdc109808f28be471a1e2c1c9052204dc40d8841105605ac41f849d01220bdc892882e83930f14148813701220bdc109881b106e21040e48151041e33dc399872f0f661d348a1867f099d0f16148813704260f144b08899041e07140478cf72356471a1e2c213015a0a4404882f7078a223c49186b710f90f1604882f70426083ca1f8cf7011e1cb48af8886852304dc04882f7052221048b4882e85230244109829109020f144c289610622244c10793a519ee0e7c397939f0e9a48844ba448181220bdc1098923126e0c44481820f274a33dc1cf872f273e1d348c8892a8523084c1488481096e1abc1e28923102623a42cc86bc8903024417b8213125e258435893a30eba1e1c8d081e903da23e4591896d06ce25142b0820b057a2362148c09105ee084c194868b125e258435884bd0b32466c9d1875d0eaa1d5c3c3872d0fb6475c67b8735122616dc0b5863112ea08a43de920309020a4239ac20f04251a2e04882f722d2074c04882f70426248c345890302d624ac91f92270f561ec439686e719ee08a48f9468b8d161e8c499468b8426166440986af096e0ca42fb868b0e6a28923d1c2d10c9a02440f6831702160b2440446bd84260ca40f681e916461fa449389330bea432497a43c581220bdc8b44137a37604dc00f81eb0022027c779801f0022027c3618091042607b4011801909ea07ac2c086690b1e0f1426886bd0382069417a87a3129620d44468861121602d404787268f47084c3d1881b106e20ac9c3882e8f47024417b821303d6024c72f820f121a240c1d08910826f46ec3d1881b026e20bc424809105ee007c0f58011013e0c6c0b5883f0c66128c8c991b08f4746ec4458091003e004404f831b02d61c0c44981eb23261e8c4b3888f0d6221fa381c213015a) (ReplayFast.packedGroup 6 0x16bc2c08b7508fd094e64b847d193d092e21a846f1a8108ce0a98159154e0c445b641f58b520c72098c131046607d211cc70b228508ce09884c102f6092c11c82450d361a4c2f6867705ee094c11992b084a74d3c54342399a6a2802119c2af048a1a4c34d85ed0ce6162c2c3817b05620adc0dd86a1009e21545a94131849605ec35084c104720abc129828b04660a3c15b81310521094e11c824b02f60a4c1298339a8362c02129c239055e1a6c34986a10bc20b543394239835a06d411c8d1502f606b40da84c10216064414782f7256108e611c817b0d3608cc0ed87a905ee094a16ac5a90c5d08e60bd824b0d661a9434981ad036a130416a810b0526063c0c88bd105160a3c04482f70bea073c9808761258a1d643ab94110a7e1e6439485af249e16049c0823885ab092c119817b09822c7c0bd869b0d2606b456182d5145a487c51391e70622477487f42d5898605ec35984c5039e2c7458d8b010bea045416a433593d6126c4f242d58906430a149c69b0d264b8a129d2b11601092e1258253035a06d4081819105ee444416392b102f62c02148d22f17b90a3e5c5849b1721094e15781bb035a040c0a6424b851e05ec34d81bb0d261a84122888d08e22aa412582af150e0acc0fa8a770bda094c155867303fe211a125c28f02f62a1c122869b0d264ac417b824b0ced0a3e0bd84c1046a12745c5828f08e22f52147c4c1060a1a6c0dd86930d422c7c2f686730b0e162c95882b310aa2d3a146c1151be10a2e5268a4684ff11c4554424b8bda07d2122c17b097e13041218bdb17a6128c5534243846a2aac24d8aa4846b12742548bd6846705ec25f84c10427006459241f582f612fc2608db0833305dc68f417b833205ec6ac419982f60f541e68199079a34bc1cd817b1ab20f346978c1f085a14946bc817b1ab210846c38d6d08fa034c2f287930e3a0dcc64e417b99ce05ea0ccc19903ea34ba108c0d119c907d66a08c4a83d7002c84741df8a02141465641c99a7a33920cccd8107a635620bdc4c1098a43646c083df1895018e0318f511c9a0884772416ba6962a120aac5f925d904de8d3879f0f564c12063c5ab280503062c4858d09f502ce2f385db09f502c60709432812b04d40cc408d8a1a0f643298dcb06ad007e132826104de335200cd31b1642127c597401181220bdc109808d0032212441184ed062620bc415881b038e054400887510eba454c8a140118426030405880b30032208c048808d10920c4c40d84ed10560544107882f038e007c008809f100e0bdc0f681df03d207ac382879d018e04dc0aa80950486036c4138b23106220cc41d8817246a21120aac019011a212404888230626206c04b8835042613b4415820f03da07ac776822f0b1e3dba04ac1df00320234424809110460c4c40d81eb03da0bdc403801f0022027c41781c7042613b4415820f02a2030405980b1018e04dc04a86d10e7a1c8c3628713012e20d40f4815502d607bc26a824b02f64dfc1448f5282f70064046858f109105ae00c8823011a212410984ed1056083c0f5858f1df505560f481eb0b0208bc7718825051230840fd41379c72395c0bd80ef007203449ce86c51cca1c4c63a40c78426030405880b3033e00644118091011a2124189881b09da20ac0a8820f105e071c00f8011013e201c17b81df03d60abc13a82bd065e209c3ab82930e52090c12280c71c7206040bd8e67046e00e48818804818f0064411808d109213b4415809105ee0c4c40d8213105e071c157832f0eaa1d2c910883f018202ac09b809720f620d2060c0191046024404688490626206c276882b02a2084c107882f038e0bdc194821101820abc16382bd065e205c413875502261cb40d186890479030600c8823012202344248313103613b441581510422084c107882f038e0ca40f681e903d6030441380c71e9a33047b5828d0345031e109832903d207ac06381a3051e0a2c7a740c783d207ac65782891985030600c8823012202344248313103613b44158151042220bc0e38213065207b40f48b23054a20ec08884bb0345006604681370182238446480910032007c27a84ef018e1ad435b81db11b2167c2af90f70d820c5411a816b078d031e04882f703da07ac9d1875d0eaa1c143a580c710f60c54047816b27b623540d291e9137a2362063c213015a024417b8311118a488446a8b2b2366233a060c213015a04dc04882f7003e004406084ed0626027c0aa80c71106083c0e493a30eaa1cb43a5823d24421a1c44a9143029e2bec8d9888c8393024418986b50d6e2274234889882af083c05687330eba08ca063c091018213b4189801f0022027c0aa80c702ae07d40e4875c83eb024417b93a324320cbc35a8913122e206423a82b110ad072604789210425055e0478091018213b4189801f0022027c0aa80c7042602b417b832903da07ac10781510e4e38e472b8c330422142c38286e9034605ec3ff80d5025e499a0aac0c7042602b419481ed03d207ac0fa88871206023c10782111866395c72481a3051e044439588e8818f07440e288868183023406081d1126d03060468091018224640b5830d12fa22840a9808f097224dc10980ad01220bdc19480c70ffe05543ae8705034605ec8f4812f039226120aac09105ee07a49d1832f0d6a0abc9818988818f)) (q (ReplayFast.packedGroup 6 0xd409883cb19f6344c01e92df19d21db2058c26d0161026601a8d07035a10bc639813106b235e464e85050b4230b4933871b0e32034c37887d3000205d46c380990c2a35042ea865307850b561c98caa852706b401a86930d4210c4317423383e2082a0dac1ad006a04c434984bf09861a84317923908f106b601a8131037606b40da84c1052610bc0a6842b05aa0f9c1f0818f07ee307c2398d59189611f411942d5852610bc01a843d05aa110c61442d588560a4c217843d07f20b5423a847318e511d61498c191b523404605822917fd11ce01a81351a0d110e63f81351a1d10f6149842d0d261a6c339843d07f30fe43298d80887b0a4c09881b5085e06b425f81bb006a053426086c7031e0f8c2158d4714a910ae14984211ad90b56149842d0d261a6c2c08673085e04c41ac82d509861304262847d17c62efc5f483671aa631a42d98d090f2220121fcc293085a361a1fbc52505250eb63b7878919290a4e697829319390db600a921a86a345f40658ceb04de09820ccd17d0002034c0cc4331806a341a149c3ad026109de51e8a3f0936290a023c175194500d61028c9d006a08246bc4035806a10b4023423382ea280a023c233006a2fdc0238131079612fc261862908f204b469790dd183d08ce13b8035008e12fc26186a1098a18a423c812d052608cc608826b0b7e0e446938383002e0db413042938a0a0a4a13bcd5d0069011e01a862904120cc463980471af209dc098835907160d4469e83f684ef082402382770662458c0d681b5032231cc0988359071612fc2608cab1a2e05dc2c79344866310c401a4277841235e401a827704d631cc211833087ef04c41e58c8f190e322c281834f007643ba1e2c03b22790cc6098835907960d446758505052232ec0bb8d168467323c6168ce4808f00d413a813106b206ec350804707d243cc2df82ad03f711bc1674047841204c41ac839d006a09d40988359008e005403e90e107e613ac8794047841232e46bc80351aba11bc6d4827501e604c41ac83cb0986130426293c12862011c167828703f60cc4391876b04650d46098835907160f2c62c8c8f193e322c069803b01ea43b41a843ad879605ea198cc8f1a76088c664431d875a00142f242d5898613141cc940c84a7143c9784211805e366201ac209026235e465c81df006a327412980ef0072084416a83e31b0e04c41ac8039079607bc38987190e2e1e243e987d1063a0cc426d85b30786194c2c243c3898613046798ced1b1d0cc64028d65084234246c7431d807207bc38c87d3097e130c61685b5025a37ac2e842d582620f2c21a8d3d052207bc69f8d3b19ca1c6432985b50d9d084664e8253007203bc6bc8cb9006a077c09883cb07ce10d469e829103de34fc67287130e320b5406885b50e6e1f4c68b8cbb049a174c0b7821084a735e40ef8cb9006a32741298c730d361a4c18e86731ace347218ec13107ce0f2c18e425382620f2c12983e7063b0a4469742d585ee1a6c0da82f11a9a087c66442cb852234fa129c22d1b010846168927e806b35e40ef8211193a361c15780350a4a02660988359007230dc0f792670e3204b43e98421097e130c67e8c4e806b35e40798131079612fc26181ad036a12d418e8175006a03bc0c78cbb03de000c06880cf0e261c6c38c90870de21b843e9928303f6000404c8329015a072c2438709155e33c42ea42119af2077c12982cb187e0c740ba80ef086a32ec69e82108597094c6bc81df052704c41e58291a5be1db438e8c3884a732b46478c2f063a03bc3f384351a7a321a122c01d083d05ae0b58aa08467140c01d90a683eb0e34655417b987214448d792de826305ec34d81bb0d2612fc0da86a1098204c45e98b2103ea102c69e825305ee091438882930bda08cc5b68aa7171a19cc14882af07860aa45ec8b5108e20ac45244291838e12fc2608bd30c6e0c9434986a106622f6416a84bf09822f4c2628bc909862f3c25a82cb14920454148832e8663071c25f84c117a64d4c3aa874b24422b6a122c131097e05ec590825305ee07d469e840b09822f4c2628bc909862f3c25a824517b6042c1868633171a2db4358815908460f14524847117b217d41e183f9057e2d4419881170eb21d743aa87990ea6495c22183f709110fe669e8280878706ec25f86a1055e0acc1e143c5864612fc2608bd30c6613145e484c3179e06ec25a86a1022a073414887ef055e0ac41e1c2a916a10a463ac875d0f321d4c0d1843d07f21222129c1ad036a094c67c824484a71a6c3498d2883eb04c425f817b16421a6c34983c51a520f1409884bf02f62c842608bd309862f3c34d81bb0d261a8417b823306262a9c5c685ed0ce6094c077810504e609b40fa8a490552045437b82b116a1094e25f817b02620f14349869b16420c4c2f686730b162a9c18782f7086a0a441e1846d04a50f0e0bd84bf098a2f242618bcf175a0f0c1b38c6902ea310a129c4bf026205ec59083c5171a2f6417b8313061e17b42608bd3098a1a4c34d867319c6094c1488aa70c9a130c5e7846f149238bc63982b713ce05d43f58d99189d0f1609884bf02f62c842608bd3037606b40da86a1098a0914085840d0322063c5c682f721b20a4413785e904ea2f641548b51056632cc6854291811212fc5b684c117a61a94349843524fa) (ReplayFast.packedGroup 6 0x2e849278b98914f28b45c7924f171122965db8a389147290c51589ff242628f2450cb790aae2eb22cacc410b2a288c51645958b2a291244fc1b708091bee30282a8852b044c37d8294913b1ce46cc42d99392277c16c89c091370b1c14048998ade192a44bc083256d225609a8e30912709cc957489185ba097c2788c60911f116c3068473888611ca2bfc57f09f522360d581b9029921ce18f88730635202e17a86431015222e28a84430be103c609a80f0910f093c18d40138c86191c00948838656077c40ec2431039180e2bf8602910303fc01348598d2e2162243cfd31f4a3f447ed8fd518f2324487142e385c6121a43dcfc50c2a4072439c26705e921be75b8fd31ce63f440198fd490d712a45464861a26618bc300820281cb039420f483b8af620ea42cc57f0c09215e940843490a3038c2ed484b8c924b22424c4b50c95204e40984788fd7062c3f548458886482a420c29904c11fa600a87e8907f061423a84bf0016028a41dc2e5042d20de0a58149031d0ed61da84048f0b2b4451a87851729201e403943b070920d61ff84be906300d41c3482f883e072400e80ba905b1a5c17082ac88570a4421541fb88da07ea415c5870d76162c33488278c0a077a160c69705c20aa2059c2c1016618ba412c2dd213d0afe15f919c904739046558e8290432e8c5c88b95247a2e7a40fd17713b5207632184fa9037476c30384fa903312a453448179392197c95889dc902b274c4e69227139d204e22384348e071c0c5d247c9967e1f245d048118a363152407cb8100be28c2406c1cf132504de252813688e711cc21a425b84b60bd4405c64709f5202682b861520a516562ca82b51679201e2628384900b185481883911c4d18266fa8fd707223f2a302c6090c0a13ea3ffc04118bd1fce22b860c8fd733fc051812b08e915e62bc81de8fd30074095444f889e11e23f3c1df05ea0f0c30647e3878641da171c2e3037d19be334866f03bd18ae310862b03bd1f6e42f86788f930ad451847c7861628d21c7cda51cde0e3c73847bda5b211e23c8c7911cf11eee30a8fec8f5307643d1d43d08f11e7e69180f48f2700c428191068c73164431c84fa8e9b37e43a68ff88f233fdc7f88ebb00663fd23bfc85d0c5d1dde04b809313411d860478a848ea305040a381be8e9b0e447f74735880a4f94943472f8cee1a5c29e80a88e57037c1eb472380f2027a381cb41056a28d237fc7030dfd1c460f8833d07860a8425a84fa8dab1b547f2470b836206a40c847098d2e1a3431746a58e121a945424709860e0c145504705889e14e4151812b08ee1832381c307286d0d3e03d834f16711bfe4cf830b13a51bde1c89106869f01ec165818700aa0d3a372c7d5239a134a370c5270d351b567fb83cd1fe11b467f78df9071e3f92367c66b08851af602083e701451aa60168c0c8d4b0c2c5c246a1889a0e0a34dc503182d1a4e025852918251a2e5648a0f056e2b5a343c475014519fe14882028cc3038401343ad8c820eb232fc9c113be0acc4e446598566076a1fdc59907f518de18f92cd0501189e32c865720ad188e28785408c37194c6cc45f997020acc5a345e78b66497a1e4d0cb0791176e1e182608ba30c5c311831a875b15e41e442eb85d60872019c0d302ea00cc1d686eb01e917162d98d0889bb41f48b88cec863b141c2b2833f08fa16cc3dd84dd0eee1cec18e43b9877212422e1cef71c8608a47a145bd8952126c54d4597810a0f1a2cac2b1056e2d4a2c9c1a9235115b695282ee8a9b0afc4e84535872e103a299c51125bd149602a8051037d13d6026839109e913de0198175213513d609a802d00c913be9208121083d13b60dd870e89cf020c0df44e5857a214201ac0351101131601a8532898700d42a640c7806a031a1d2c0350749130601a93e2897f00d498444b5806a15b206ec03501b9122601a8c30890f00d49924483806a49d2240c03527c111fe01a926088eb00d49984473806a1712221c03527bd10f601a9342885700d47c843f9806a4faa1fbc03521e90dbe01a836e878700d42e14351806a42221a7c0351095039601a80e4866300d459a42cb806a4192149c0350fe50a4601a8534848700d485f41df806a1aa20dfc035037d072601a85c5255906ee55b8242836b15cc10b81ad8afa45c20ccc2b70aad04c601791ce81ef143489c40f3960a0d9c58140998ed2207a01acd73006a10c401a8293035a02640968d7902620f2c25f84c303be10bc2128479071606640798c8f193e32b42d990b081e7066404c812d097e00d414984c308f20e2c212842f035a35e40ef80f302620f2c1488d3f1a6618542d980f6833300d421783c281ef15240d68d7903be04c41e587c90f8e1dac3e9834f1b2634fa01ac099025a03dc0da8d3d035a1a8401a86930c5e0cc46bc813107960a040ef81db0c2a32b421082ca81ef10b4198809918e604d46088331035a35e404c8c73026a04c41e585030522301204cc0991aba00d435081bb035a026407b81f1055635e464e85050a82499c38d80cb0de216f467581990b7e0d4204cc1ad1af232742828131079602641fb80ef185a10d414881c887ef31cc0d68d79193a0fdc04c86a1006a1a4c317850502620f2c25f84c1052234fc30a81db020a042c5038a53093a295a1fbc099078706b46bc8c9d0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4fd459c4a9389f6230c2ba437b86f6016a546c52f10612a264b7821695074b641c092970a6e0aaa540d1c909f5298e4ee808f153923ae0ef84c50c19089e113822d1ddd23664758f0a91af235c53188d91e15235e53188d7282d175603e83e88b9f175426a85ce94ff46e40004881821a22021aec35d004d29ee03d932894df3dd47ec82231e0d038e071826294c739b4780822f1f81297626e857d19a9243e4878fc494af213c20040e581ca10d217ecaf905fa2cda1eecd2b03ee0f746be4319a48e0c6252acbad0e1e2de2528cb851702126c5bf4a4da25619da4ded255163125fe2d790a926651efe28285290f7d0f6e4bf83db1379291e10988e091ef3cdc749822f20a523d647b88f5045e08c47874a45a71e4dca432d3490b5d0c265808a6906122c921e0c57510ca0ddc1e0466b8cd6199441343db87b63a32383c6ad0e0d29061bb825b876613ea0b1c16304b5289e0c58185037d28969e2826494471a7c42c40e7807644fa071c0e301cd283e060859d0a79280e35186950c5d0f062ba83c093cb2c5c2ab8afe86334a6c18c45799e363c8472045758aea15e24e0d293078d26f674183d52025266674383d12049262e18583051619189619686010969176631285d89313129c550497d8d7219da413c32d104d221e7fb8e9102e63b4a42dc285110e0a023c9c4070d3e1a642e5884e8e0b0c245ac448b89160faa30fc60510b5176630f84b50bb10e361c6879280ab0154382434f991a0d3a43ec30510f921b624f886c8993071c264495b8ae2256a428c1b910a108d62538234803f16fc00f43b98c8625f20b4c1690771153608e854c8183004406049878b16161c00884fa852307c414844c9897213224c2c3051b5d09c618782708e570f2c395498399aa33b22bfc0110afd260687e8c9127dd25465d18ba10d5a254237dc2a9261e20f20f4c6fb03d20a924a8ca0514622e645678ba116be2e4c5478ba30bea0454194895092ff40e474883d1202d216e987885a8dfb2afc5778b0716121bf4581465995d2196458048fd9fb23f141ec8fd483eb3c247e38fcf03ea3f7a3e4c8fd0f91039e07381be92d325a4540497d84aa0bba4bdc01d02ce32f24bcc6bf0c5d25a69a6896892ef2c2457581db267229b24bac1c706671ac419949518c6a25423f7c6b11a9e1fba4b0c09110be25824b9c5eb108525c642b828292df13c42bd88c303bd0bee17d8b688aff210c2bf496d839e28b24b2c4a512c925ae2fa8b4492d32d6c54383031721259e59e8acb17122de41fe8b8692cb1abc872930492c7388480b83932099258635d8678908f162c35d88470152476a45cc6bb03e20cf40f488b89037206c0ef4675861e18fc33a43c9879213ea289c5130b21257e23c84250ef521260b088488ceb17b433a495182a2254207dc0fb020e009a4aec36f14f921260d9875f02be21224adc51b07c216441b1863d001a15723fcc6b10b9a1fe2301c6970c051b4e369831e92b3181429e4291867a0a424abc4e909e218341214955898a20c24a9c3e11b21253e6fb8fb9026a3ae21b6c36d070916f61c88dcc86d30da42de8aa1093a2efa0b2c1650921253672182251ded252e115821f1cc1252673b8f0d04423dea4a3ca65060e29c2492d27712490bfe17f8a64928b0be41828a7e9287093c1764941975a2de45d892b3152924fe9fa8388927b3dcc857821f1f0924ee6958cab193124e657b8af315f248f457a493785f20c1453149359cda3c041108f708eff162c2c385ab0b5221743bf8665018d24cea1c8d5092630bcc0b185db05dd24be7c08e7b04423c42495c16902ce192a493c32d107a009c0df80e7055924966448c3b04423312491ccd70fa9248674182211f11247e173831b02c243a248ecccf04423262145c28b14910afe12782be9237128424e8bac923342f490d8917802a0e22480c31f06360b04480491587b635ba489c6070a7924468928b00921f4e447ea490d9d2e08847cf48fb91f608b447d82231f050186017806092171a5435385ae8e3f14a438f8bfc8cfb19f4111822d1efd24267b88f0104463f02483c68f1901240e18d831f1203093c17a48ff91fe36fc1138dc491ff088c1168de291f74ec477c48f984de331a47bce951e7208ac7fd48f59c8208b473c4095805a0252479c3e3254123c67ce821f1ff523be50b85ed146923b618f831b04ce212a284c5090ca64e52475cf79043e3f02474c3611df9239e70a8dc90446379a460c57b042d22f645e88c114f60c0454948e5844e3e3a471c1f711c6336c65448e3845208bc64248e196421c3c58048db8af6077a46cc22b1ce9235e116822f1cd923567838e73045e3f621c7c38f045e370a469cb17224a2bfa350c0350d4206fa07bd00b1fd63afc07b8fa891a32da45e180211709233e3b68354919b4dfc46682292731233671d82231cb123262178284918f2eb48928b78918b22f493748c38a5a1832460c2f9060e2a0a45fcb7116b60c045c848bd860a0c2c17f8b629177016c0ae48b983fe22ca45bc8b7170a0c045ac46758d7619d245bc30705f22da2456c8ad148228841598a2a916b110c1e182829167161c2c580a9104d22c6334856f0b2104de5bd8b8517022de45ac813716fd22be5d58ad3175a2de490f8b64915b349415882b7169122ae0f8833d040650ec33f48a99462) (q (ReplayFast.packedGroup 6 0xd3603f84e6823316b42d485a700220534392888d023e3bcc4b7855b0aa613ec544844325a1040607b80a500e2040c080801100e2169c2d485ad04b615840a691132772223408f8851151a046495d855b0aa6202c1a6831708e6223c261434d844e0b2e16581da823316b42d3834c8203004403885a70b5216b412d80f7014a02242b089d10a9a04040d781b70372047c546840702324aec2ad855303220bdc1868313102e11cc44784fb071e19141fb438f91a222bc09b89610d62466c56a411992de103463040f780e2096c00887c70b520fcc08c80710b4e16a42b0825b0b5a00446cb838f076e053488993b910a2156c2a980f710160c521dbc5d5167103de2a9855b0b5a16a42d3801111c6053488993b910a2187c07b438f84b616b42d3807124f244540a693b9071d04660388011076e04644e843b78b520fcc12d8071076e154c2ad85ad0b52169c008845b020a238c392857f08e62a4a2bfc5a907d10ede2d685a724f244540a68725071f047c1a6c96f21bd096e03881d7071e0edc2d4825b014a3bcc05285a90afa34e41a6911f07f7196446a425b8b522d04779807103ae0e3c1db831f062a18fc2ad85530b4e16a42b085ad00222d040d581a510160f0c2bf839f09f60ecc12d92bb07f51d061118eb287f7076c4db8b1115820fec58b43b78022169c2d681a50ab6154c1db861f00e2051c1c781d7035615842d48a451b2e318c23f80f685972b9c1598afe81ef154c2d4812d08b60b2c1c3867b117a1b443a080f68c3f0cc454042cb8b5a16a42d382cb11150ede03881d70b5215f43ed861e871f0e3c1db85530ab601c40eb81ab034e06942d685a90b4e004441c8ae490b3352c38b483980220c3c44189010d2e116c3f3438f876e154c03881d7035616b42d485a710760fdc0a38839071e0c6a41cc2dd223e223a3edc3e901490ede1db861f8b5223d21dbc5530ab600440d585a70b5a01c40a388b509f609ec0eb81a50ac216a405287db2392318c24191890c3e1a5c42c8d29076e22f4368836921151f6e03881d7014a16a45a042e3a26e0b8a3e4c09d013620e23e3c103023205320a0c1410be711d459c44f981c211fa1e4c77721f50efe1df87c913f90efe18287c6812b18542808094875b112c47542f3877e245a0f9c65303e501c610585a90abe01c2165c0110fb50a9642f90aa81e7292c5088a2d14021ad4056887c80e303cc2b08a0900e246ec36185a7054a1154165880106710b2e26881c103520b2a152c5a701e61584504807123761b0c22a84d10382069c0d482cb1002165451b82a50556093c34b838f05e650349f68ef2871f17b485542f3863622fc36842cb8a7e4e6c1658fd905e615f446642f3880a50341c742cb952a2de45d78ba9060a4dba079c5530ab6242403886c309a206ac0d381a507e60fa403e808908aa119c8dd83cb0a7e00446cb82cb013e0e1c00780290b4e4f9c239857d075a0f2454983f70ac60edc15285f319da098c21a82f3198e0bdc32688d9131e0d5c0ed88ef00be13e407988e691df282c47786b52335236646c81f31fb124262a9855b00e21b0c26881ab034e06941f983e900fa022422a846723760f2c00885a71b2e0b2c2be838708e64f9c27d8a93075a0edc152824f16aa240c59a88bd0da224244514a0980e2280e8dd80a4932306ac938477f8efe17845014961a2d22bcc5ac48fd814a1fae05180150fd51d863b089c880e301c410548e5970a290c1588b4a91b715f41f547c9860e28223decebd026a37ea038c55f00e11c0e22c847323bd0d5e57f933703b507ce0f98356899749e446d8c60889f4cfc5c0444793be0adc4ca43dd8ca62342038c20b11fa2b3403887bd0b523bcc2be834d07da1652038cacd0f7a2b3447e85a70b52156c2a985ad0f9222b423c807105ee4d64227916925760bdc4c881d30aa6156c2d485ad0b4e0044961844b1106096c9fa877511c60fdc318885f06361c0c0c29185141a488c2ca425ba586441499580151b2e289c3ba88e280e311e445685530ab62584223807125a623943684071942a00442258883099601c467f80a50b2a042c1ee848304f501c61f4807104b5132e50a8089002244142658d970b2a042c1f48071111215d427d4447811215f486f926d07d2090c2ca844b088e4554265461fa5b20044541838727ea002c0518ab70c3d23f647e820a889f11e4008927924da01ec2be8883089e112c1718401265a4b2a47ec5a911fa2cd25a0c57d07d12cd67e2817b1e0d1d163a2916b2511020604081be8d9f1b3c33284c5130d2cae6558f06960f024c04b89a722d2267a581cb0322d24da2581cacb041e2d6a57dccf722ba3c1257bcb8d26ee2f6256fc53d11052b362b0820a941b00d423a81bf097e028c1ff83e88db7076c58482b71439132e4c887c90996283425286e70e061ec436d44cb93221f240e98a0d210a132a506c1d3238e47cc5668a0d15bd1a6e07e8183006a009a1b5c35306d61a6a57ac01111061a5c91240718bbe09f41f983c3011201c20f9d0a303e52bce2c1863512c9253e2518bec859706a40d385d5059524264a78d371b8a04d475043fb8d660fea46ccf031f91089e46c822712112b9618d885f16a92b5e0d8805a95a344242a345dd8bba17ac27d4ab7870e503402983b308092aae9d6940c954b4f945414a9b8b3e) (ReplayFast.packedGroup 6 0x14b46d1428f961224dc30c831714da084e14784a5042524de49782f7126e244248fc011014a07ac49f890091c3329448c8365123e15ac401920b055e238421a840b03b647bc19b87590f3210ec5968b1d094a2ca24b2c435065a0a6c26e8ced2872031a470c5ab0b4a160417e486d97e62fac9278a5885fb0abc38788e105fa2cdc536886d165d24de0ed89b5004a2afa48fc2af1612200c90584350816285c0ed4917a3de1e5220ec2bd100632942b0839d0b560e2c22b860d123224ec25a8591122e146420e4917821609cc49b441d8ac2329440182bd08ae18341c5893b018e18c41ce891908ce0b1c1b28581055e107404480a5126607ac1c494070156205c17b830d086a102c48b891f0ad60cbc3ac875d0f321ba406289c3233e27ca48fcb5f159e4dac45449178aae20344b289c4901b2e945cd9095146915fe3ac8799122d0b6e406857e839f1c3c5c88a2d171e1abc0e782da89db074c406441d8b56329440182bd0ac2115c306838b127612d42c880c70c620e7448c8467058e16041578011008a2c0458282f7123e10d4588940707b606a443b818f083a28140b184ed154e2e344ba8bda89db13b48788b90962350e4122c245078d0b6e3879397167a0b6c5164b0588ae205a580cca50712005462688ef05ee247c01a81dd061a0f6c4e2cb031dea32ac7c440ed8022009c076809e8bb727142ed40f7814a00fc07b4af98d3e2c8c156812526912b5e45a88eb0c7e25c2490c9211e352aeea038388957301dc05d415b82b610d255ac45711dd238e1ce84572472238c2629026875b15bc1d684b49567011494a818f15ae21e2536c84b053642ea428d24b13f906ee0dd885093d712dc25d84bd17bd26ae769904d1e6a30b47d849a78952129c4f54909934e268c25289aa8aa3154448449f98522080a4cfca0914d9253e5ce849f1719084e1478499173d06ee109801909322cca0b1c16303762a9c55d849f156520ce94081ff204d0cd619a89f7129e279a19ac8330669253e24f89fa916712942558a6c9067129424c89f885fb1c3c17e45a390ba25e2279c5051975019636e800300c903b60ae80ec85fb2cdc5848af905fa13ca18ec32d116502ce41980b2846b0f4c18e4163846a253a011c02302c50dfe2d1837e92df1ac49ea45778aee44da330c1ed0cc1223e347888e8fcf0cac3f347a983ae1ea239ac38b0e69180e34f8602929b15dc4b748b38d7622ca059c60101651c460f687108a130f64284437986f20ed2443c88715722af424d8ab486f30de44cf494ba02e34dc79a492f92962534497498b9fca34dc78749479316251a579c00d1905240608480fd004d221e48084a9093a2fc20bcc179110d056e0c8815b02c2107a573cb2b1f89171e07092b50b8e097255bc20907391eee3dd8fe8952715cc88591bc8fd302043f4855c926f029430cca93156e186217fc93705fe2bba4cec09313392b967378cab1c7502062cb80810ab92b4616193b8959b3adc7ed8f07226a3f4a50bc557142e4254582494b929624ba55bc22b043e397a549ce411dea08947874a0b9416076a3edc68f0fb52a367cc82d31f612a260e9930695071854789487b90f64062540c60510a90aae0ff82aa94ff07fc1054a0b957e0adc5054a6b873a4a3c105494fa66a253a531c1bd0d4e1012508c39120552836196829b096928266d88499094e29aa4fac4050806168c1c340a18e1602823cac5f5022a1e54220487f82ea4bf21a2c5011e6d05e60bc83448bc721fc2f18f230a023c7a4f8cfe702f63c424d4c29b05c2077a4cfc877080d26364d2899f131a33844d449c5865609721dac02710ee0ed24d9c9b3138a27c41fe89f493073b0476a83931b6d258622a91de8d37061c34d494f97b612845f7417982ee05e4718494594fe0192473c8e7162d245e5ab919f17d524261bb839c9203253c5f948ef92e245c445748e79432076c9738ae685b30b644ca4705a4964d4a277c4eb19da13ba37ec6fd16010c0e58c8aff162e4acc53342fb888a44b216fc1af05be0ab20b5c16b05f61c14168830302d5238ea1c88ae91b3195c6cc4877816e21da468c051080d233682a901d0726389a45fc407016e1572146cb97051a28ba457ccf5050504e634781388f8b1f14671437f86fe244a446d1fb20ee171e2e39224911720f4156487f8bc6143c282902290bf4c5492742fb85f62e1217ec2fd1611214600c8b36907305842484817850610d44c1897082ab2d5c0aa8bea8fb71a5c34f86a31035165e2b885968f8f040c88642ef849e0afc34b82ee81ef061c343407181ee11c403845f98bf22f02392c83b0ba919664a29371150d037e66a80df22e117562be84948b27012c2948ad08aff449487889d28a9b29d41598a9e8a5b37f46ec942d1bed139e2738ba306162a3a273c307060a2aea22fc1d308bd11fe3b0912514c50fee8f7887e81ef03dc105438f8b06174a174c035037e01fc013425b96862de41598bae81ef01c423580f682030c6c136884a81ef040412d807101ee040c08cd113031d03de08c810101ee096c2b085ad0b52169c038838f07f60cb488f92d92312038423f86970a5a10c48558801063e2c3c1848a450da20ba441843fb8b5203dc080811910020fea1c7c14d22264ee42c9888d023e2a342038ef311aa1cac32c411980e2096c08081050231))) (q (q (ReplayFast.packedGroup 6 0x15841028907121607ec1ce816d02aa0c7c18b82df22de488c04d843507d2062c41e8351006a20d20aac38b01d2037c22b84670ac208140fd839d02da0f2c14385e32752241c21a83e902aa15f4156856d288e231462b88ff0f361c7c47d416d92164ea4483816d063e0c5c16f843505d245fc2be856d05320a3477942e989de33b495382ad0afa06dc0928aba851b07ac0c58835144d09562be8ef282db4ea4483843502aa0ab40d79447014a03942ea8a4482ab33b452e907c81cb058c4a3906b0612244459040df81d2004422b80df02160554072922301360fa421a8561057a242c55b816d030a062c01a833306a1084e2b584ed1461073e35784ce81cb158406f810b086a102c07493e902aa07ac67f808902de119c236846f08ae0abc1c5801112160e7443286ab057a4b74102812b0bc605b417b8267061a06143f5818b107e289c93680290aa202ac1ff80e5039e0cd44e282e92332253c5d141cf851a32ac7a08f1904a905b655a857d102d05562b080e901be45bc085846708ae0e741b282bd25ba4d7c9f48801061a073c355815516a22b6c4f38b8d179e2db48cf879d02ad05561c580e922de115c022846d08de0abc008815511ba15440ae80e5042605b20aac15506f2084e2ab821286f305843928ef2839f16bc98b8ef282db1c3c27684cd0f5e1e6445383d70af203646558e5c82ab1c3c3c284ed238a1ebc3cc88a70e563bca072c41b10c5037e0b685ad01d2037c05283b701be02940748b41057a0abc233816d0d76037c04480e505ee23b422b838b08de11b41ce80a507960d9450284350816252c3638887039e05545478aaf10be0cba0aad3a1065e1d643cc8155249e128c5f341cf839e0cbc3ac8799249e0de4558849b15590de62548ca117d1073e435934081cb115c06f80a505060394127837d115d039615e897081bf11bc0b6846d01d21aec346868f08ce0abc06f842504e609a41f9880101ca50141788163040a06bc15689f1039e139a072c2af12d2291410d848f0691037e07483f302da03a406f86bb0636119c1c5880101ca15f48b881631295095678e942b1dd503960b686bb08ce03a41c5837881bf03a496e82bd02da1a3434a846f0506119c0ee845712e2095406f8817222e23ba06fc45709d2154490b80df01c905b62b0845701d216bc0b6839d2692365c1f9437d91be25c20b6c0e90b5e242c233846f08ae0e2c05281dd073a4d2400a8017006a25fc99483d706f21c8433a816c86f302941bc81630b8634dc72e4379814a23b4522434982c627c219bce951dae05cc7fd4333a49a0ffc05d42fd9f423fda174c557094a203216dc58b0b0e256418e428f941a4a9a146cec31e3a4a147d641b5922a311a074c0e90b16161c2c78561073a16ac2d2838b002211bc236845708ce06d40fd832d063a20ac302882709d60ddc1b7863d237a0f0412cc38b12721bf417c86d5138906d615e85ed12760434085827304d219dc05281dd221618f43f483db0cb2262a086c10d0cd211cc475410d8bda2b5a074c46d01d103fe575919f165103a623380e881db06d447640e9851e15841ce85ab0b4a0814157801108de115c07481fb065a2114076856b04b2043407f80ef166e1ac419b87590df2287409d81151651043612c82af0ac216942d5839d06ca0a3c237845701d200442c4858d03f6209c31880ed0ad60cb442285e3050e08142c0838b063e251c19787590f3221b4199810d086a102c0ed843b16510966157855701d903fe2c4858d0c0a0cb42d585a508e60304424837d01fd0436579921b167214b2076c0e90b5616942b081fb065a004414785890b1a181422b839d040a03b408684eb078611cc156810901fa04941bc8388821b03b415782050ac20a3c2c4858d01d207ec00885ab0b4a209c1968845073a11bc22b8b090c0a1604060837d109203fc07789010136221446d864b021a122c357849b05190436318892f05ee20b416d811103a643c48a28a3481ff16242c6860512ca10d415684ef034e06dc4428259124d03b614780e916120f2c18f8947161a299425489f081d30a3c1e585ab0b4a0abc1c5893b01d203b4239810b04e6155c273898a81db158423780e90ad60e2c49d82bd08ae0a3c2c4839d06ca16ac2d28581055e0304475837d0c620ba417e85cd084609ac13a80ed0aae139c19787ef0afd03a620e838b0ac224ec22b846f051e0e742d585a5055e004407484eb08e62464077810d021603fc139837907722ecc4a883490952122e5d28b9b249228d21a4ca8b152249244fe40e9883a0e2c2b0893b057a115c237828f0b120e741b285ab0b4a0abc06088eb06fa0ddc3188bb301d20ba417e85cd084609ac13a848b069203b69af93c3288e026c076448b974a2e6c48b8a3486931abc2548a8b15221e544fe42e980221094086810b01fe09cc134888103ba04ac495816905d20d2217ec561073a0a3c060837706fa0e2c49d82bd08ae11bc2c685890b56169421a82fd1076122c0ee88ed105d122e29b8011061a2124875848b110a062c04e80bb06a110761c5828f0796252a074cb3f17422b3c4548b93064e17dc8f7879d01d10bf614188e315690a3e236841d194a15841ce85ab0b4a1604237845708ce07ec48c88e1123e0a3c2b582fd0c320c5c53681ba8a5b018ca1a938d0a52151c3e190872412) (ReplayFast.packedGroup 6 0x4a1c2d1836912be22b40fa418381ba02942178b3900fa0fa454d8d970305037e06e80a5085e2ce403e83e90b1e2a6c01f8d970f1e037c0c1c45701d2158441740df885e1a9417b85a912790376218818d01ba037c2c7867a81bf46ec36381870306004406e809b1202149401f869b0206042c218842f084a01c406f82d307d2121c35f862d21520a742d742d3886210bc36381870306004406e809b1202149403880df237600fc34d8103021610949fb85890b1a20e416f84790c5a0b4a16fc74305d10b4e2179287086201c406f82af01de1164296429d8d324a6c94840dda3760bf401f80a305be01f400881eb0d8e03dc0db92ab030e06340c184310b8e4c349fa86a108624c3409c81b70206162c35d82930cee1dec06e895f0a9e25e414e853c81bb479c218930d02161aec27c8103084a037422c82cf142a0b4c7dd45c7807e028c03e8011084a07ac0b286c701ee06dc955810b031a501c31288190b8e06ec49c8a8d1fed189616f86c701ee0bf465292c30206042c218842f12be180435f86250a2625e441ad2870f2b0abc4f242fd807e028c03e8011084a07ac0b292ab02160634218867b23760bf216fc1eb030e1b1c081818308da119c01f80a300fa004421281652556042c0c68431085e20d433d82df055e1e5417683010daa291a41ac1eb0d8e03dc0db8457007e028c03e842f01d2501c2d4882f89da01c429d8388905b4bcc61e82a685bf089c16f8338890f257c16742d39eea121c1698fa4903f1afc4304725993205ec69546c7867a07c43638209085e01c2363c6c704660cf2363c90b0d8e1c946958c99021635240bd46c78d2a10c434e8149112619dc93c832b085e03a449e89bd1a310c061808b0d05f22bf2180c301060e2bba03fc07f0d8d126e0e8832f0eba1ba406280af0932126c5e4849f17c1126e1d0849b178d12665e58be309322f9240cc15f0b8e0bb240bc4010aee100a1b0cdef1c4e0d846db480d877a22023f7d04d1c423cd416a90168fd33c7480f889d20411eee23e89808f3f1eec7dc479b9f763fe430a8ffc8d1f0bfc49a429b8d1e0a6c2ed479588ea01ec14c888c8f0b146431c83a48e0f2e145bf870715091e0e45f8ce28ef718e433b85908c7315bc31c473f8e7e30f20d1c50f005e07ba0a3c02d1b3105060a3814080d31e740d18069087d1cae10282808e4b0f9c65845f382ea00020a2c3e3212104fe449818d028a04fc2f947218d7616ba32dc0c50cb6038216fc2df1fc51bce31f92d48da7112c4aa42df9e320b7c7d0821f045a0f347ca46738ce6153c38486728d932a943bd46c7a40a15dc0ef416b82d60da44f846ab86a2212c2cb4107820e0112346cb0f012626da11dc2090475191e0cb924723fd0bbe33d9205279508ee103807081670bbc482820d03e208ea009c905137e191c0ff868d002602ca33ac5b501a21e7a2fec115240d17ee31785af0bf617f406046458396017c35a82b7279a491228fc51f03bd187e30f8b8d039a292230fc1d512d917562f68720879f406c80983d3202d0c961ec83ce84730c9405682388b970f640bd45c38802101c0db80808983077c14d84c0889b277c0478a9e80af113402b45c1a51e2344101457f949a0a0a1d7c3af24021b222bdc445122512560d284948af33294101456d86fe211a191c32706462cea021ce29008636b22b5c283116a099430f9101194915664eb89c71392278440f89d4870311541c045519b5a3a6c1c88e8a8a5b286458b8b19268e3874589451f8af60862277c6551b3113b6217839c899b37bc7d983931f550ff65748b1b163a0ff456144c98a2e0d8a17ec1bb05f912864a384a0894f42bc115878289433dcc4c5425984b22e941858a90892709541f7448d9c4e41541c8903082572a7c5c18bbd24262f1202bc0570255122e748822f1e69114e16487a288a33664823443b87223a1a20ec19512fa24bc31e8124835b06b4425441b9e820e44793440b88fa0f4c58f43f3886a111426e4117a67a28ec08b8a20870f114429b85c10c190c66262838685d7021418c875e8107020c3af857b05d50f0602c839904150ee65e28b8505662d2a1dbc6f3212d0df64a3912305fd0de67cf82231e750d4636982ec86672f0c8b48b84863312341e34309953a0bc68b48a8485d31f6c22942df843e08b47c6421b85be22cc10d42df964a2064590421d97022ed456a8a9d177608745e142ad918e2a5448d8baa851b040c94a842f0299096618383051579087605a84c8843729c42538b36824b28240928db08427491c10d821d0c8a123a0fdcf3720a6088c7cd416d9e6a3a441108f9882ab3c447d38ebd185a4002092c99f09422cba072c56b09d903862b582130396273a06fc0e9002205b40aa842508ce11bc06f80e9055e15849d480e1255e0c641f98801148d03862b080e9073a037c0fd890b02aa11bc00880e501c20a6409283f3007e4c4c0c384750d35049606f856101d207ec07282991216055407b88f481cb03a42b0851f073a037c0fd82052752241c0aa842508ae00442e582ad035e049424980e507e60fa4520807d286103962b080e92752037c0fd8907040a0ab40d782f102aa1094249839d15f2119c22b80e5123e00fc95580a30aa201f412c40e5a0e203920aac0e9002205540b6c6bb0ce615649d4415588ce115c06f80e90022)) (q (ReplayFast.packedGroup 6 0xb1c15e82c90afe0bdc3348313061e006c03540838b16161c35d858f00221f6c40d837f14c6261c08783c680d700440358011160e11e4623881a80d72c0c66780828037162c2c7816b009e42e42f686bb06c6003c15e857f061e0c4c33482f705920b1c10282af001a486c2d2800b00f219342d484d108aa06940d481ab08420c64846840700d605040c3896700361d643aa86f90e9603cc5e68b6b15b2463c55140f381e617f452540f399c203ca0c3c9e9132e272c67089e2828305044c6810d812604320a0c097021b12347208e311d1e051c6d54083903611e2027c16b00f2162c2c386bb0b1e16a4008804f0b4a0814041810d02820bdc3348315104e0cac1b7881b10ba0b3c23581b509f623ac9438186836b0524239418789d6061c1ed91710559061e2be86ab12f6191c2ae41418b16161c35d858f028206d41e48e7914fa2c3c195863f07b6061c2be8930836b4a1c7b9853706de0bfa086c58b0b0e1aec0868141032a41c427580fd03ea4ad40da8a93127907d627580110c0a49041b78262836b43dc3ca410d8b16161c35d858f002219a41888827237a07d40da866f10ba0b3c08181d7021a2aca0dacd2b036a2c3a0fad0af250e3e140868221188d0436334862b0cde13141678103111d020e03c808306264d7a041c5a900f205ac02785ed03ea178c16482bd0b4a1aec326808308aa0a748579287119a1ce40f7810d1b321c6413484250fa6094c7d740838b1e01e40b58271052216a40b5804f0bda0b2416385a50b16161c35d8011250e11e422987db04e6020c49e42718b5201e40b5804f0bda07d416482c70b4a162c2c386bb00220a74943847908a6206c1398271118224f214ec58f05230f2441141f59a5606d439241e9802215b204cc58b0b0e1aec1b783150a7a0502027c6bb0132169403c804f217a07a4334861883d301c4082c2910b81013e0b585a90d76161c2c5804f00f2004408286970d461f6c21e9286820b16941b791bd020a19bc30c4105923a311a04cc5a503d1013e03c816b0132161c2c5804f0b4a04140f4c8b900e1013e008885d0bc2013a0c3c58b0b0e0044196882b0c0a257473c4105915a0b2c08285ed05020a1421a830f250102662d49007121e3f142c789d50b022b4c5bc80ad03a2061c87b8bad21861d54396874b03d202620c3c3c915c902660b791e7030e2d943d380990e4d07a6569820d217a33dc5d341878c9a479c5b2820f244212cc7bb416b82b603a403885a501d216a445c8a6a82b710bc064413f921a3cea064c13f0bda11bc1c580790d760e5c210846702b607c419e82050b4a1cac45c828507860324189866903ba10aa0adc58b0d7619342d480110b4a1cbc18791bd00d738bc105826702d601ac0ad85b30b6a3eba035ce2f00d639146cc8e9880d711447568ef91e7a374c7948f4109ee034c1a0804d00d505ae7178f3b02d641520c1d05f1d3e05d4770416b8faa141438a86cb0a8e30042948f5e82b714042e987df0fb21c7436581ef0a8e30042948ee6827f16a4008846f08da0e5c09f820b0b4a0b6c167413f884211b423780790b16161c35d80110b4a081445c8a15027e13ec14886690c7e23040ca868e827f163c27585c10f8a21ba03cc58f0b52029403c86a30d4e0cf436381f11112350409f83970a7904fe03c86c70b1e02940d981ab03220c4c44486a70d760cb467f85db0ce21a743519385130d01e62d2858f014a33fc2c585870d7616a400880b1027e11bc22b846d02b61ffc1cb8869085a1084020807900f644bc0c1872f032208140b5877a8307163c052801110561faa0b5d1e7080243dc044864d0b0207040c5872f03fe15ac50a81db0dfa24e435a82f922c23f0c75a8df3028e3ef20adc13f08ae02c42c78cff0b16161c35d801108e603a427d816b083e10d4332815a82d71aec31e815b852201c209fc58f014a43dc2c585870d7616a40088d41027e13ec0b5815b062619bc0c286690da614e40c3415b82d61aec2c780a5027e350405890f703d633fc2c585870b5200440c881610306056c33586650d9e17b433f8187906a082a0adc19102be41bc385801109f643dc21a815b0af6116c0f881ff12e21cd447341838bc21c0a0b5cd410162163c0528cff0d76062c0b585e1224e1c0a0b5c58f014a075c0c581a90022161c2c586bb027e13ec6a080b121ee16a423c860710360dbc3328933086a1ea439788330e6a1cac1ab89e482d306c40d4818e828300442ee858f0ef504fe6a080b108e504ae226812a8277274c25189cc821f19043af90ca81bf39cc0ba8eb681bb427c38892d8816310bc21280110d8e00fc04480ef01ba1c8c3c78c63167202946cb8141021e01f40b483e90b022a6c2c785890b1a037c0b5846908aa119c361838309a207040d3813f00e2060c058831b03d2202c29892870256228c08b88ad0275060e3688a81115a3c046558fb8827f05ac36184d10382037459c86c70282119c6cb8a9b08aa0e0c23480df014a10bc03e83e90b1e160401f8c63021e10940b4808901de0abc09f86d1057a045c09588a3027704ec38386f90eb21c120b5c0df01ba02942178b3900fa0fa42c78a9b007e318c3638141021e10940b483cb00ee1e3c3918183030e04fc13482ed03ea1b440b541f583ba1a820c3c58d0b12163c217801100e24f942d48431085e) (ReplayFast.packedGroup 6 0x326c69685a91aee4874668803d033606846ab8075188a1df20d0c3e51405066e2d2921d19a212f425c84bb096e066c4f789f313ee087c68d841927ea1dd421a419b811206840cd80c50dc61cb469685a91aee16ac34184b70a62341429680e9183a0e4c5c04531807a36146bb85010d1212dc15786150a62332c2948d45196e1fc402c886115c101ae18f806a8ad718d45ae454f82160a5a29cc2f920a514de9d490aa8a631854491452f900202041ed452d83a24eea156cba716f22ec44ea80af0d620c1c8cc419f806a0e0a09ec05f03961ebc3d886f90dce04f40cf82ac8a570ec4a214525942a21ba0e4c373005e303a002c005039102a600280a8874b00141d2451f800a170a260c00509810c6600283188a2300144d443ad800a0eb227cc00511f90206002808089ef001427c44cb800a1c0a263c0050d0d038e00280e2898b001451344c3800a15d225fc0050cdd12d6002894c896700142ec44ab800a206a244c0051169121e00286a0890700144184473800a11ca171c00505c51206002884488eb00144034453800a1d42228c0050c5500d600280348887001426140c7800a031a21ec005097d10ee00284b48857001424443f7800a120a1e7c00509010f0e002847486df0014221433d800a10f2196c00507ed0cae00283c28527001414941df800a077a0dfc005037d0c96057814086430acc53a42db836e4c82156c1cb166109c605b890084cb1a5c40e4257800a1e144bc4235801e095c37d4231a1b619720fbc3cf064a40f41e6904e837315f440b41b386de132a06ec0dd251d004e0488601002506ae00282ac828b167c16d9442819b00142bb851e80cf168438c87d30c2a194c2e740618b6649746c94005800a10b40fb40059b0601840028d7480c3018464c80050d4e1a542d78c4724ee1b62030cc99019a019c0fb8d41067a14a40f1814500c236546118d5f06e60cfc2b2871303561ee42d98d8880c3019c0fb8d41065606cc93680608367051403381f71a821b1c0d581b91b1a31f46b185b306e63334684414580ce07dc34e81b300fa05141f184e1138106e632986c7067a14a40d581b91ab6051c63541b9867a078c11a8d68835710840fb40cd800a14146284005993203341178005188d03362d48d7c80f304d42f94005800a3262030cc09184d00160fb80671a8235f44798d550aca142c60d86c718de4a841e58bf9046202240dc8321035608249db8d0301c204d42a0926700c21c4c00280cd019e1dbc90780af0755019e64c81f70736242c13881f710d20f9c363833d03c60cac19680790d7a4fcc67f880300ce05bc132842b18f63584677803901a20cfc954804b184910ae13886c707160cf428294150f961c745a687d484e309c4623441d803607d2138c561121649dc48e41c7838e4d7442842318d2a06ac26841f7883a08c40fb8c0304e208bc6134271837206ac138929884631074695823b18ce35d419e839300620e3c049869283ef07dc2c0841d011210ac64c41f783ee0224118842b195108c6118822f191107de64c81f70d8e30ec1168c52883b1074623442b84562494690441d8d8e07da0e4c1b102c20722200c77124d10e9628c884307490ff630a87b480df04cc09790b48093012403786c4876f1c3c542438f872650aa1bec0d3076d0dae0bb81731d390cee2da833a869b195c76e433b8ba644ec19d431d91e23ce2187ced70e823a9a17fc16b1d4e00b46e642fda1720a12054c4fb015212d433c40658072188c93380650e350186933800300c10be681d83d320990a6e28385b3212e1e243eb838e837b14ac3f1407f837a01fa07bc6c701ed039634f829a81c3038426380e483ab075454442e388e2223a16fc4ff06d50406080831e852b0ad414a41f387b207ca16dc52f15550b4e2cf855b0b5d0ab61a68218838f070c0e281c713250a7679b82918b7a3c92146c7db10ba11e2138c57324ee0b8a112ce451df208949c6425d83ae21e20fac51b12a507a66d58de9044237320dac3171279061e1bc905682d700bc01c8db682ab055435986b5170105565e086b7170505060e991ad0cb50496014809f1c5d043e0878f370a063c6a087c5050a224062086c6c310c903ce0eb828c813336ac21d8e928107020c25584a51539020e4c48bc280d7251c7b9401b8b1e05ac2c5804f06c6003490d85a5001601e435d85a90036082c45c88ab0c31006e2c7816b0b16013c1b1800d24361694007800b00f2161c2d48011040a006c0358083063a0b6c0fa81290705020e2c7858b06c6003490d806b055e1694007800b2172161c35d80110bb6020c1c1809910ba0b3c096846b135603cc30c831510960492079c36300160e0c85c864d032a19c421089e510ce076c1fe810d22ca26ea04cc0f3013219bc0ca40f38d4606cc0d5818f0131020e22d8459059d01ae2d2858f0b160d8c007800d0d7601ac2ed810f01e607a434e8082821f479c1a886ab232d03ce2c7858b217203cc2f08469021e19a420e410f8022162c2c3885d12fa031c3fd899081e7163c2c58363001e097400590b90b0e1aec167812d08d603cc216814b0cee0c540c781b120de27d2079c6690c7a06541be812502a901ae2c7858b06c6003c2c386bb00220c7441381f512b6227a00dc58f02d6162c0278363001a486c2d2800f00f242e42c386bb0bda)))) (q (q (q (ReplayFast.packedGroup 6 0x994953425f8f1217120f6c03903d9097671386531c4908067988ecf03db188c38d86f10e261e246cc90970946426a094c909134e4d944fd40bb8022154c2ad84fb0abe255c4618443063500fe01f81fd0252427c1e18660802f19c400b826f062a19c405d82dd1de5037e06f8fd4817702ec33681ed04ba0804121859d0bb9097600b86670cda02ec63189070b7e09bc13082dd03da14542d3832d0a220a84511915900e102ee2df826f002e318c13140178b7e02a4189831104c6097c00e8017024202ec12e8cff098a0f8c15582d3040103c68248f391fb23b5c80d80f11c490b4e11d890684bb02a418880bb0b7e0c4c131801d04be3674336866704ba080426082a105cd09762df81ed22924a4428e884e817702a418983110cda199c05d84c10b7e07b44b940bb8b7e02a4189831104be098c0908017003a19b412e84c505e20b8416980ba85e302a418885bf0626098c00e825f042a07b42f58a2284bb02a42df83130622098c12f801d03da09741f8851d05c20854511425d81520c4485685bf0626098c007801703da09742f0842d07ae0ce446a42e7885a01c2170c5bf03da210c10040a98bd602a2155c59f017502a635d86f301524e9c93940a98d761bcc85694470b7e07b48f280a910860aac1048720828302b40a040758aae26ec3a28ac480df01d4037406980ea01a211cc07504710a6e03a9174848b01d4386421d80ea1f02100c66d0cce077a0c2c313221d04660eb811882031ae4339404583ea03a42b8851303aa0e740388059103e15c40fa80550202011400880e90a260e7403880591006061422282fb048a0ef42a5418583ea15c408081d50869040600885a503ea03a42b88513073a01c402c85ab00aa06142128101040246ec0c485d10216491c0dd87ee840304040fa85710b2213f428981d50716160417b831f0636071c136924701b20bd4318846702c608043f48cab1ba23d147a0833b1dfd08068d890f1151e273c5d083fb173904062b88100830b07d42b88513073a32940ea847708c64c9c1ff818508a604068378597112e04020c2d113008a097418f831b0c6e0a0442d82e10fcd01560fa85710a260e740748071100607540528d511a22062c67f93fb030a0ffc0df80552872031a0eac519281506d61a1847f10ea2e144e487fd08be1eb40ce8ac680d71a94041836900d62f0c4ee8a9d17022eb404786b1233202ac057907b176901ae1b480830d4a01ac25489e1170a2ec404786b7233202ac057907b177101ae35282f0809f2f0c4ee8a9d17021ac443e819d1309007e008804f0b52007c2eb86650749007e0da804f0a321afc30e843b00d6164414d80c106060fcc29d8a6b250e007c8dd84710bd2498c4f2401f803e1afc0278519036a004430e843b0b220f9414d884301820e9490e830307e6080463187230846059487585e90bb60d4200fc6bf0b02013c28c81b50c3a10ec035859107ca0a6c060921d06060fcc29d8a6b28864a1c007803f013a4cb435281d5043a45c400f805304f611c4931846913c90876234804f0a321afc30e843b0b220a6c06081b500220e94875858107ca01ac18183f314d614eca2192870402027435281d5007e0da410e847103b9087604493bd087a228c17387bd1f7d07562e68111035e069c8df8423092208741b481d50cc644945c243f3836a082a181ca7f01810a6e027861d037b16ec06341b58c52013a035c51907ce17842c8404f809e11b46a04053898a0c6a027c5a50b521afc008921d00a6013c195806b07ca16242fd858d01820b2416281bd10ba0fcc29e406b8656029467f806b05920b142ed406b8c5e1c243008a2504c1014e35f820510c217ec0f5404fa43a16a42d286bf05361a5c38482af01d20b24027806b082207ac2c7858d2376279494381b500a624a40af8302882301ac02785a905361c2416480e9055e1a5c90e85a50d7e1044943838509be13ac209858f013606d442480bb06061022209d28708ea24f2208d1bb13c90c0e00883170316121c56f406b8b520a6c38482c9014a0f2c2c7831f0941013e2d4829b0e120b2407482af0b4a104402780a507ca163c202806b035246fc1814411801602e49fb8404809f16a414d8709059203a415785a50d7e00440279151013a0ed4065816f016227942f183d1a15e32ec4c1404f85360f440278ca487a316949fa80a3007e33fc2d48709059a0b24074921d0b021afc00880890c72162c1e8884b09950f460da89b71582286457f8af1015a072c393429b8b52031c310820a833714541b784fa80eb01d414d834b0476066a1d4c13519b9066e6bb80751936066c63885a10e261e2420984231ad50a6e2168d2c833710c403acd8500ea35fc6b8829b1a5a0f6425687a70ed2066a14dcd7100ea35fc6c283d118e212e4208829b075110467f983a887a30f4462480411ae201d46bf8d850ca612e425b84291ad63fcc20883cb07a61e346ab87a500fa2fec25843d180ea35fc1178c9a875310846b54075875212bc03a8d851892355c696850d07a10ea625780751b0a31246ab8d71097212dc1ea8419075112be03a8d85189212bc20e8d2c895f16a46bb8d71006e34c43b6871d0faa326a20cc7790e761e9c20884af1ad605d42148c7087a30f4449683a8833714cc64d40758b4a01d46a086bd08ce4fd422b89ea80eb) (ReplayFast.packedGroup 6 0x1f541158e9e842710b41cb842f00a605ac0e18007084205cc06c8ebb01a607b4740900902ea13ca06ccf3b1e1e38bc1098ead0a020362109c345181905ce0ca83410a360d8c0068e2f0086084c7218f111d563d147a08c6502e6034c2d985010dd6004c3c49097082a11ec21b855d187a3cbc775806d07460b4a109ce2f06ca084c75d90052002034c3118d990b66143c389871924ce1e243e99097082a324c319924f0c26433c3cb4213842608ac74e42139c5e094c109822b0dde3a6c38c837284a708ac7194213a1360c2c0a341c3884241142108e8f072e05ac28d8363001a10bc0298421085a070c1ea904704263ccc70f8ed1206e14140ba83730ae20f1c65d871b248e03443788faf00f23f4c129822b0175094e1338314842710841cb816b0a360d8c00690370ae20f1c4ad929a8387014c2109047084210b48258421085e070c00981751da1070e1cb842f032a05bc2808181084205ac28d8363001a3b4465d822101a23e5c65f8fae83031084799416b800e3ce4033c2a5000f10b40338f3b00ce3cd41cb80072122137c9618041010e108400380671e660e5c84884fd085e036617f8ea7181a3c3a043c1eb070a028c05280b70989019e1cb80072122137c9618053085e108421680871da2412c70f9045208e194c1b980670e261c647e990870fa6094c7d780d9045a02ea06cce1f04ce08147b18bfd050e22441118f96810f05ac84884e109fa02241b2808703023b6482a8e2701a64a347ed81ef19761c4c0bb87891ffa03641a38d09082e40fc23d90cc81b3424427182672582036481f84910815036684884df01b106061b28089212213f4043816b0c3503669fe84c522b1021e0b58e2120a23b4c0f781470b66034c65d87130e32195493381c30f121f4c84b84151926054c92787010301001e029842f084210b415f848b05660b6c28385b3045e373479b8ea7012a3c1c8c98205010e3ba47968529000d021e043821301b10b6e79d8ed90a1621fa10ec79d04390b4e0f19072857f1084747822f1e650ace7188e9703da3902158ce3503da3a7a155d06303da3b7a152c42d20ae413c210842f209207b476b427f9e2a07b47ff42659d7619541a642638ca63fda11dcfe103da3c2a11cc01b18a900de01b8031007a3682118c2b716ed085e00885df0bde210a0ffc1cf0d5e08c20acd04f0caa4142080c159047102a602982af01521784008877f00220402054c0a903fe014c2c7890683ff0abc11d80a9261e163c10b40a9a1ee038405482f706220c4c36d8339131e024c50591c70dce1d6c90c809301c2471c371872d015a0504012868122da2d82054c23b055e004435d801b0cf219ec8f2863b015217740ff82a684770abc50a85ed26d9083e189801b274d05fe0a8820f02fd08d600d821790a606620b8c17125390666029801b0e4102ce029819880272a1c05980130aae2a9a0ccc01b0a6d004e543801308d62802009c01303322a8c6708467152902ce54382af00260acc15b8a77140229a4059846b154d02ce00989a30d6a2984056923722d21eac17b86590e5a02ca0ccc013150e066415b8217140106660098199154e459454341999346066454a8013150e11843228a008333004c2338aa7150e118c0cc8a008027004c15782350aae2a1a009ca8704fe280411a801314ee0ac42ab4013955208d4543916905ee19640098a68846b2a9c2348aa8842f1194554846105662a9c53b8a690c160afc32c916880cb1404032419b813a026c0cd407583b61bf435a807484130fe422889f9041501460288ab8840f06d4027419b846a009a0a2c30d26bd048e28586230ca62162079c0110769014e029823a80ff0f6479a405380fe0824217855b0abe15842d480110842014c36480f3085a0a9409140f3802246ec07984788247216c18f8947019b3aec05dcff71ffa3fd40f68f0e80a701fc2d685a7041210bc2ad855f0ac216a42a980110a7e014c091911308d610b415280f3017603340a240f381e61f1c3e49090828b0c6c45e828512ee45a4433412380a616b42d38209085e156c2af85610b52154c0088479085a46ec26882a5034a02ec066831b050a285411340cd802209943f340bb896a18dc27d8331042d027e779863711e9014e2b08421041210bc2af85a900a61324950842d001a116c779857d042a4b44292405388b600442a985610ab6169c2d6842100fe0824217855f0b5210b41af82a509260f8c04f860311060b6c5378a1505020a141fb812300a5027e936878f25a205bc50a8eb71fb23c1c7ed8fd301a6141c65d407f8b5a169c217855b0ac216a400883f5084202ec216909100820f8c9fa809f028a501ca21816f0e1621dc225807f01960bfc37a830f030e03d437586ef0ede1c643118f2d1e660e9c79c40bb8b5a169c1038209085e156c2b085a90aa600440cd84c9085a003400782a501760514a03944325b2112c44180cd07ee098a05dc5a9002215842178209040e169c2d6819b085a0a94264800f0ab6157c2a9857d017646ec0ca80f308f24b6415585db04c10aae140830d07ed02ee2be85a9002210bc10485a70b5a066c21682a50aa6156c131832b09f60eec155828510b602ec22a816302d90aae18f861884c70a0413086188337156c2d4855300220fbc1d9857d09f6066c19582a505022914130c011062e)) (q (ReplayFast.packedGroup 6 0x2a48b48bad17b62f3c35890790eb21dcc1ca8367179206e477940a98c3e2e340548b9082b70bbc77940a9a2d2073c3d5874b02b63bca009c42d08d2006421780070016004c0dd8bac80271c249e58013015206ee04c92d7045e0a720adc2810482083496882d716b502a617b916916f1004e142819501522c3c009821b08360cdc117855082531efc7264073857a0a3a005c00b0b56169428d815b083a31542c88803194a15bc21d812901420064210845708a2119c247860d057a283495380728253002c28d815b0b2215bc6528c55083a16ac2d285a9003210bc210842d08de11b4233820b0192070c24787110e5606ea005c5a50b5204a40cc820b194a16ac28d85a506c6002c10185910ade1c44006921b212242e4216872b254e18620bbc0671d8d04a628d9091217205dc28d82390a360d8c45880c7030e0bdc157800f212216942108451091e06644018ca501ca0b1c15e860d08aa2284094816d03d2017c14540e581ca4a9a0bbc19502ed070e2ca93928253279c00d89cb224a04a48bf8334838301ec99741bf93762c840498b0900362cdc18386b123362b120d0c67d063905fe0088234810b1a5c16082a904da13da01bc0370e72371c0158e3e804f21dc0138085080905ae35f85fa82cb0c7c0b240a78e5a1d2c0bf405587ca02940c5801b194a068402a85a5003e21a4053911b02d6204c56882e2830f15c400d8590810b02140df417782f2004a09ec13d246d05ce9c68225043e08ac731416b9266031a0b2c42f1d76108421680ba82bb1e6c0ed41398bce188a099c61525c102ce1228731047902a60ca8db30025028621780e8812326740094039807600e495c407d86e2188a03bc0fb031d01d624a91be80e706540b1892e80df140497e40499c4228448264019814a028400c842f288d006600c820501420104003842f00ee016c67f8041085a028402480b3085e024403b835b08da119c210801900e60abc0448007004e01f420180a900ea039403780e38b5610ec2c840a9803210b415e80b301420104216842f050601dc024835b08da0294233842100e64aac00c82af000e02a42d585a5194a2bd41fb40a988060224037c2ff01b202ec03783350c4e208424c8557015e2fcc8f7852c814301040528087255600640398049028610b4233845706b613e414c82bd016606ec95388b10de900660208073009210b407180a5031a021c0b7927d084211bc2338457019213e405081bb003202a456640e3885a49f4464842f009201cc2338421019202cc0dd40a181420a02064ced31faa4114710904d012a4142050c29f041501d60528041255624a4003927d0092119c236842109da01cc048835b00ee1e4c86c80750416511c0ed838b011207ac0ae819103820284154813914461bf40dd91ef0602160475d91611bf640045fa8fbe814311bc2368a15044e03242bc407580e610840248091000e0d6c020927d09da01dc3c9846d08de119c04482af01424aac0ee892900e90286102804109da01dc04880a5288e22ec0c8407780ee0282037c06f209d036676b8ed91d4e3aec2778ed080e70364210807281b301048e9931f22b210840b2404988420294024807390d220e2024c42f08420294024816f212213f48228ed325fa3cd2037cff7045a3cd2024c007085a10bc21080a500de01246a0927d008201cca23816f2556131c06c81d927520de491283dc80e742442708007085a10bc21080a500de01246a0927d00e60bdc0b7830d18c203648dd83330ca6061a06cd029053a12343299135061d01ce8dd81ba80df05bc84884e309c213f46a080410c9a19ec18883130316021c63081b701c60bfc0c3830f212619d47d7406787223b52024c0a500ce424427184fd08423504217842d24fa05bca23806f01b2012432682ff1dae424c82b406f9a8249f400392d6809310bc033944702de424427184fd0842350493e80d9009236ec97e8dd4809349f4216842f1a82108484884fd09c6019c0b7944701b201247a382ab20b9012693e842f1a82108484884fd09c6019c0b7944701b20d04217944702de424427084fd1a8210b40038133061a31840b58eaf1e86329c7a58f2b1df6034c01690930b66426c293804d03ca194432784010dd62514954843900921ee4039856900dd05ae1b987150d964bf46008eca826710846a0842d026605ac8304133885e511c17b909109c210846a0808902e63abc7a1802d012a08ec0a18317248e4334100847d177e28f45bf8651026645820b9c16f212213f46a092fd1dba05ae5878b19093e21a441c8b1481b33cfc76d90591c562fd47ee8cbb019603447db82671081019e84884fd08423504217842d24fa010400380a502de021c108903320b238ac1c88066810f062c2634067842240cc79f90591c56149c3c58372800f0e5c2168007084210bc06c80411a82424426f84fd2586019c043816b20c23b64805817702e505ae0b581c304a6084c75781771e85094e6dd81771c59084e0b581c3005e0c2c6cc421182e605ac0e1c1c31d5e36ec132821083874bf47a186a91ba905ce7a592fd1db105ae801827f1d75019e2108007072e03646a080671e7d03661cb816b0a360d8c00580d9116216ac18c844b018d03660e1839702d610bc71780530842001c216817301b2084c46c8ed906d6034c07a86ef0e32) (ReplayFast.packedGroup 6 0x58a034d17108f2004414684ab15be220c172836506fe02840f4404f80ba006c00782af009d0176039801b001e01740b2405f823e121423e8c7680bb10742d584d1034a1084248800f27e610bc22a842d00e6006c00282050b02017c02e82670f21019e71e81291cf90176164812b057a045c71781c7055e0a0c18d82d100d2228c38388290e0a1ad4033875722c21ca43df823705b2393c7258e551ca601743664069822e0c8c0e387610e0a1ad43ac875d0f321f9403380e50bea10fc50f84410a0230043e187cb0e6e1c740348c790faa3702034c04d0dee02f40d7806881cb27640478a9880cf4b144cd896a80bf10742d584d10352501c0d284210922003c9f9842f08aa10b415e82c900e6006c002879104ce019c07289b300be03fa072d0f9140e28cc529921314b5019e00d800f06360b4420e940727e638bc02980e50276019c09e8543028630b493380d31f5d050e4748f3a827b3cdc82a904703da4132033d4070b56014c0338ec7067a0b940c7413b85a238bc1b040e5801e10749f980e501ff388470c81431b55039628d801b001e0c6c20e849100e600149f982050b4a16ac02980e5243620ec00a83192052123414e804903da05da072c05f038e0044157887302da063c34b812f15be0d94072813b0d21039638282250eba26944d7817113d901ce00d8005001e4fcc17b86a5128e0efc16482bd04b210bc216828304821bfc02f83af1b3e29cc1838a7880df0efc27391ef027a1bfa02dc0b904e205a2007c05b000a350428d82050b4a16ac0088053085e46ec0ca816901c20bdc00d81f5280e003c1648621062e2b7c1b282c505920abc22c806f058a0b24433406f865e1d643cc92b101fd003e02d91bb003607d40028421107210b423c8d410a3610bc0b49407032a0bdc070929502de16942d5801100a60abc2c0800f0b120ba42558365107601cc0508e231b6e389c70f806f1b99028607080a1102a203c02f8a35244e28ba050c32f25621d743c380a1234227bc02f8a4e8143284c4d8864515c101ce0cc816d14a20cbc958875d0e9e2ed2007c05b2376006c0fa84211072350428d842f02d2501c0ca82f70b56014c157800b18aa16441b18007116210ec00780e5028a05b419a80930132126c09b405b8036016c1f3801880b7028428d85a50b560044029819506b2329440188110b2218e4039843b072e4a540b4820500b608243f941b5802212cc905416382c601220d7c1e103ce3bf20d6ccab079a3cb20cec4a71ee50666564855715a9063e7538e3104423aca0b0c21f1bd20b547c4414b9e6e3e6c10f8ff8829307b474741439c3e00cc6db40bba09a0124600902a810333542cb82ec809f1a94035804f036a0eda002c0050176075c2d281430102510c28f936700aa21c2040c0bb000a02042d281d708b6120c0cc8ca4828702ec002808103ae050c215932d098e20da040c005017611ac0eb82cd058e0abc0d781b102be058404094070dfa076c8b281be800b052416380bb031e163c23581d700a604b422d814b1a820f9412584dd0b56169400284730f6e0bdc18b81ad083e032c0ce81aba68e234a0cec5e31306499c857418f859a0b1c00d819d2415052e0c7917b032902ee00d85ab059a0b1c05d85a5090102ee02982c7029204b4102831f128e02ec17f8ff91ffa37e47ac85010b2502ee0a482c7128e0c7c75d8053059a0b0c7b98d41017616240a581430356186205dc0531ee6146c3a6859108760e1c05d41c58b16161c42e84be822307143fe90d70221027e254809e844b073442f8d0c84371384278857114ad085e2d58472842b324c80a42139f5632ac77e4211842a2094947415b917a250c4a340979b2e0faa048c091012e056a100c3cb014a0f6a08fd0a50f4245e2088c4a9011e5092061c46b08e22e840eb810315a22cfc2fb82010112273c2378b8104222e3410982c713a2044408f8019173210345af944705ee0c4c5d191ef0c6a160c10b889b0b9a19743fa87f70f321f9437484410c2e0e44061421784de215a109c46b16110846235820100221f240a68b08840311ac100821106262c22108c1190402084416383168423057c8b9411982060462100c1030329060e27482f282d715540b540f59f6a1bc43b5923120461084217905b1db2060c06d80f483671aec0d9408d8a12136c04641e584e609d421a40f38b3e03ca0a6c2c713a100160d28004824f049c1bd411b823605320ecc031071d073e28083fc8387130c1754017802e23e2045c503011506f627883ac8377093c416419d8b7206f20c9c36f236d064661e807082ff064c0c893f527f1056e04789b8812f025c048409f88be1ff40ce85b70f59010e18291688027006404f80130016010c17b88d7067210bc21682848087027c02180130032001c005842f08423bcc106857d037221bc054caf722d22e3c5168b8715f62b2a04fc019001610bc216811902fe027a021c01908d6014c005801100863bcc36185af2376166c429831f25ee085c217828080871b0c02980130016235c52283390b2a010c98b85ae8087513c127843304f5004e236800b003210bc21680130992108423880a914362c3c021805f1371010e0218e1f1b9a389c6db8dab04ba4692054c01308e2116426485170a7e11a4216842f000e0064005834b05fa0bdc006861f02b6))) (q (q (ReplayFast.packedGroup 6 0x76143801c808f015c80d80031e36005c307810f007240740178ec10272405414085c901d601747f2820d2502011c2ff841f22e2015449040478d7e005a017c425202a015c80d8003007200bc7e28f1b2032407403087d4805f00bc78d4039886201747f28057203600e47d5826f1e363b04338810f063e108c023403980ae406c0018fc520323c6c76085a10e321d2400b860f00c600e415d40639d82090402b901b00063f1480c8f1b0b421c5436580170c1e0a247ae84d307161cfc943401780ae406c0018fc51e36406402e8fe500c6146400b8fab00ce076c13c8ec11c0a0344946406780ae406c0018fc51e3601747f280630a32005c7d590190846405406d84311d821684389871b0e6e1bc49f782b522f9018e02b901b0006082c02b901b00063c6c80c887b203a043c70283730e321f4c10a80572036000c7e2901d10f63c6c80c8e0506e61c5436581cf201e1c643e98d932032043c26c85490716103a02ec21f1e35015e1118f1a803b007415d4047a02a05bc97e4039803a3f12017c02f1c09006614382891eba4a3c80784f51c09003690e88da8017003400c800b1c4236ac1ea8e190a36061a006c00d007210bc00184211e6e3cec7998f07012a3a9a006c039085e002c00c800307361084264800d00523cec7998f071c823a9c79a813507aa0df4796847b0ab900e62108047085e002c00c805700a6107401c4057808e16a48264047885e000c29f804708420322023c42f000e00640018421008d013e0d186150e3204c43e98c14808f1414023804f0346185438d87190e2a1bc43e986cb1926073c76480791d11013e2828eb70c4607b438a8fcd0d960e4460040479fb63b6428283a9026a40d41c881c8807300e41ea82b11d3100e68218ecd03da410201ac2311451009e0d090df11e9008e02080a2803f1a14779401d9c0a04d4760400f9b9a3c946038ea6800b1abc25287808007006c00f8003001e03a400282050b4a16ac00e8479004e09d40114027859e0c5c2888b228047008c00e801f0006003c07480050b4a16ac139830d03ca11cc40992db018e10ec3254023801e03a4002801f003a11e400182050b4a16ac02982af18b6077418f8c6d0046204c0f2804f08e611249438a0f014a14bc4a0401d8006003c2d285ab00a646ec62d831f063631b42f1826705a211cc0118961019600746318125004e42bc01a8213285e1cf4378876b06aa3a8c71f926b1e3900d67238f451e46011c76c40278bc607bc389871b0e2a1cdc365802704260934a1784d90a8e03d2013c8cd285e1332011c0ed0005007e22c80030b4a00440e282c9063e46ec0b7831708a2192400780530c52178c17b80e9003e032c07e83d10355007e00780e9000a000c2d28011038a0b2418f91bb01c216ac18b84510c86188442486490c520b1400f82f7040a014c15784cb01de06240848027250e283c3c1802307b62952013c057033e00d40134023822e294419787590df2496413b40038072008c164801b0006003c07480050b4a16ac00882af0b02018c244806708f205549af870b0112487402e851904d6108c6cd89291072501c44c84ab0b12156409b87450331017600780e90046019c001935f243a018ca238005059211e401c82bd00a60abc027897100ba057c9e2864927b222843f7814b0daa06b40b08f1a80cf46ec00140638046042c001404f8592003c07480050f45008e0118039801e014c0ce921d1279008e01183cb0036003c07493b51315008e00d800f01d20014102805300460b3c00f803700724ed434680668073003c00d8ca500a600e2011c01b194a003c029802300734a1c49e800f01d242f41b64023850e003c029801b100632940da85e301d208149da8df91ff21c7c7ac40038036003c0748005038e014c157803901de013c0119287215e3dcc0588431128e22f41df80370bc62334164826905a207bc12c84cd0e2601bc2da90870e6e0934124800301ae03541938295053602aca0383810a4207e405686fe8047013c00780e9040a014c3528063243a00dc0114063801e03a40278039040a014c35280b1006e0804031404f801e03a401c93fb009e1a94007803701d2081402980670eee262a027c57d0072003c07480050b56014c1578f73128e22f4164826904b20bb49ab806e8073003c074820500a600e42be804f006e24f4352892f286a018e0b9806328562522027c3e5014900e600780e9000a16ac02982af00721a944a392870592096403784d10352501c22a800f01d216949d78383012e329201cc00f040203a410285a50b56014c7b98ebb0072008c052804f06de030429080691fd234dc789406981163c343df8f56809f014c102800f01d23dcc75d8039004602946318d97003e013a02ec58d0b1200443ed82050b4a16ac02983cf141d013e00780e9000a08142d285ab00a610d423980c10af611e420f807524521a5c1c18a0e80470fac1e48066801f006c28d804f06b23154011800f27e61862011c01b009e003c28d820500220c6c18f82c9057a099c02e8c551162329440180c710e6008c30681b102ce049c1ae405d86b2013e21080730036003c027831f085a10bc066404f884210bc0078073083a4fcc3c882bd0592013c28d805d00e6107400d8005001e4fcc10285a50b56014c1578581063645c40348589037a) (ReplayFast.packedGroup 6 0x116014944303ea4a1a01ace731d0e3a4c72081331d2d00ce23588ac8017002c0148053001e0e2c9438d410132006c0fa80030c120124216848d006a04d470c8033084240a201ac00f02ea4a1c00084210de240a43ee85b30066364c81d400fa4ca00540bb8db68017003c001800b0b1e018c1f38035023211ac352830900d6081a01ac00f0016018c1a5801507ce163c01a82f7032a1a9201ac00f0016018c2d5834b002a0f9c1f085890b1e146c0018581006a013402289d7139226b48b481cd016a27744b791510eba1d544d08753014e017c4e3917113b50136008833322a246fc55081a701be05e44728a81063d0116005858f00c6003c2d5803503960d2c00a83e700a6000c022804d150a1d8406f88951b550136031834b002a0f9c2c4851b00520044001858123764a541468b81018e490c318816b0b9a07fa022c00b0b1e018c00785ab006a072c1a5801507ce1624029851b00520044001858112de1ac43aa872d009a01148dd9295051a031c92186310ff205aa022c00b00c60112026c0df011e22548c1404580a6000c52f8a970466452a01aca43132a28e451586b1015e45a443e8a3f22a227fa005c00b001f16a40068029001e0f2c018cd371b9a3cdc0188034801f00a41ce800300e201140448d11014a07ac00780f7031a006c65282ad04061b54151829f276a038c28c827c801f00a40069389021e233c00186df0e3a30e40078f06808b043c0068037005201148168e931e6e388c0268d37012637fa022c5a50b5600a40088003006a011461c87150d96134c2a38c010a423f2c4cc81930c2a15f409f40459b9a3c947208093071900d669b86e11e4900a60148003006a00a400193e50b52082a01ac39700e24f9422b912c8053000c029820b005230f4225840f000616ac03280c7217a4a3c2c6851b0a3210d429d92c30b3e021407b8618805316ac001839700e24a3c02d802908de00441bb80630c721464001859f07321a5c12b856f217a006c40188dd072e0e2c01a80450386056c03381db04fa093c42d880d0c9500d603180030b3e0e641bb801104ae2374a0380b700c602941cb838b00360044001804f15ca00d4048404f803600440018073006b220442d402980220ddc031805b0c72146427e80030b3e0e6434b82570c620e5c038928f050e006c46e838b0b0205bc0349407015606dc05b82a90f8e01bc27280fb049e00a4083829701120bdc8a880e100f2013c040803500c22e3c5b7872715b900d65d280350e4e2b8a030c4a500c102065708ba10e4e2dca027d1ef0102013c65583c51d4d013e02780010dda1bbc3a38719057207bc8b0408181020032027ced91d4636d40278ec4810332ac6e681351db21854756407980062b9a037c0030036167c031839700e24a3c02d8697100621240349407035206dc037407383b6018c19c898f1416119c01281be80df05fc160831680d3167c00d806300b61a5c00883770c721464001839904ae0e5c038928f217a0e2c022854f0ade1a5c00d81db00ce0c0485d90cd0c31019e001806880b7000c1cb8071251e0e642cf90bd003623740ef82090542016c28c80670022501c0d880b705ea01cc180806e80e709f414080fb063501be953815c80cf006c031839707320e2c00180450102019c18081db00d301a4655879e80d33c5c5418f0080b7000c1cb8071251e167c0ef82a305420e6446e8287217a006c031880306ee0dd41c580110b2215c40c19407036206a417a846710c601bc0b7817f00b624040348087084600a43f7807319563bf403c8ea50f763aa203cc0d1228e13540734073872e0032037c2f50402240c45e834880d300440bf89010e560c5a031c00306b2018c034853b00e101a61ac85a90739019e001876680c70d64001807106b2019c00185ab0b4a16242c6801109f60dbc195827d0b52163c1ce806314d60f0403283890c0a215444181210636041c079406786b2000c03885890b1a00442d485ab0b4a163c1ac838b0796000c1ce8a6b00ca14ec30289190e22220c13083011315019629d80030b4a16ac06e40638b121634008800300e214ec27d800300e2016422b80b12692085a030d0f123622e8202ec50f0271015e28080d30b660dcc0a3806502721c4c38a86ad025e18443c486cb0bca10542a386330882148c10e40479c823ce41ef8f34801710b4005403987321174086401d803a098c7fe401d8c4e056200cce230c2a37d200bc4ff1e710056217800d801a014c80c80171f123c6c4838e05003a0b4400a8a7b0366437c9ff803905ba32d47d58ec101a20dcc389871b0e6e1b7493d8247203a006466c82751f8900e60068f1b203608b47f2401d802e3e249368015801a406c78d822f1d0500360298003002a21ec00b8f890ae6007400681d4803b005c7c4921d1d06007478d40159e3600547f2803904563a0a01cc017243a3e2200ac0531e36005c7c4810f002a15040f78ec1196a00da00ac0171f12014c80c810f0e2a1b2c00a85210a8900562b9821909a6005485e838b005f0e14943401d84563f9200bc057203616a402b901b00063f1478d9019002e183c0178ec10b421c643a4801d008e406478d802f1d82168438c87d3002e183c0878039203a04e480a819724b63eaa023c04700ae406c0018fc520323c6c0178ec10b421c643a480170c1e)) (q (ReplayFast.packedGroup 6 0x344c1909d119900061c580030a7e29ec9ff807b003e241c0088041038205bc0af801d05ba0c340c5888b059e04b422d80010906003a009c53f0415002e003807b21be158c2be800b0162001400f8003002e0bfc63a87bf0e261c6c38a8f611d6237743c4876b0d96232c2a3800d09b2008c1e58f65024634247b484271ec5002e29f8007000649b4483857d000a004410280090016004c0e0801b037201441a78005003e000c00b82ff18ea1c543658c011c1e3b1c5fa8fca803701640cd928e8027000c1f4400b80f6008c69b800c8013001c001807b0afa0f2c01181f6800f001400f822f00350016001853f004a00140068009053a001c1f7802500060952004c0250006011c00280151d4e009400d8dcd0056007c0018017002600a43e187cb0ede08a477a82050afa3ba479681e300961a4c38f8c2b0b260cfc03685650756002405f80bd02261664067800a8027001400680250036007c001801304523bd42be83ee800b009c17b853f004a373400d801f0006005c1a58f2107261fb40ec82290ec61d947748ef50ede1b2c1028c010a8e134c2be8f071e4a135c290860f07da3cb4002805900da0eac01c83f5264e02a2013c025000623d2012c02501623a9a012c027001a009479980d3005a3c1c2d88dcc805b009c006801f00fe37340ec82051dd100a610294151dd1009679a84230049009e79a842d004b009400f8003002e3cec3298029001a21a4796856507a6009c2c28f3304be1f32014cf3b00760232013c6530aca0f4c2848585001a1f3c3658c01282a3c9429a8ee8804b007c001853f002e0a446e690af072621a400a8f2d1d4e001c216856507963cd479d86530b0a1f343c485c50301007e0018f390006007c0068025085e3b5a012c0031c4a009c00f800d005200947b3402780063894001801f002a009c76b401f803e0abc1a58071000600c400f803d0a7e000c01688090dc9007e0018fd91e7200c4102801e80630e4c712401f80063d9c00f80b11c4a009476b402d80063ce400f802d006202c476b403180060abc1a580ef084603c2016c003040a3f62014c003002e3ce4014842d20ad00a60018d7b0c4632ac38a800d0d96300481780570a6a4122013c393001a10b4827905703da10848244025805a1efa010c05311ed001600193e52802001200bc505002d006e00d8e41003f0d2c0bd80031001006e741842d1c823a5c741842f1c623a0c21081491d21002e19480b2800b0014157800b003e006c56080211591006e00f801b15a9007e00f801b02aa02b4157800b000a0474012887d0f8e2a745338021804245a2012c1551702074c26787b10dce03143e38760804304743e392fb0d4a4ba453e401f803600144e489dd136e45a40108307060a271c4f0817d1341006e235800b80a6000c157868b003628dc01289c91456072c00593f1003e2dea012c01b146e1a2c223802502aa113c0498140804b111c0e8801b146e1a2c0298003055e4fc4452801f8b32014c04991c70dc61cb4012401b8036007c223808f001646ec22682b713fd002e0058478803f002c00f847880370d5c005805300060014157801b139228ac5be81cb022a007c0aa844f064a2dec2cf868b2752241c3908329015a2e140138a85164e4c445bf856b16b222dc0804027939204445768b5916fe06ec295401f80162df451581151392072c1ab80530006001415793f127521a2c5bd8599003e4a74399802584661fc200fd1bb150a053c0a9815116fe2d6412782f50afa01d200dc35700a6000c00282af088e006c36193f10d16229448385af251202b42cc859b0dc61ba4013872d02ae0bdc3f8919903e21ad4153824f16cd006e2238155089e0504345400b80a6000c002845b06ae1a2c97c800b088e02b400d859f27e2055439093ed116e007a00dc45b0016111c00282af0d164b640f88003114a452c11f8733073e1ba4944808907de024c51b400b800a116c157868b1706006c0058455089d006e4e48b8308b61a2c029800327e2113c00d8025146d006e22d800300a64fc4227859f000a0d5c97c8b5914560abc84f825125b207f412080110d820ed45c2849724462a12005c9c925b207c45bd914b0e661ecc97a40058016001416588ad003606142a6401b800a22b423580430bf1002e1dc88ad0016001400d91c30a99006e456801b115a11ac2fc800500220b2c0a687c904b60c1c1d0400b88d617e2002cac9000a000c32f80ad17060b2c54280290d76002c01981550bf21f8424e85d516fd00a6456802908d62e02014ca850772027c32f4005915a197c05682af018600a41dc8119115a0abc0eb81030236197c0e9801105960224002825b013a026c07c4029841e0b2a00dc2af0231002e3b0808f0641000e2d4801b001600a42cf94430b56000c0318783006207d41ce4003801600a42cf8407017202dc0d481b10022510c00183cb0b1e0f849f383e507624a1c006810f006e0d4c3b286cb017621341b440038b56006c00580292886167c3c18031008a000a018c0290022086c2cf858b0c7a209c0824003801600a4a21859f080e02e405b81a9036202ac008821b000616440fa8519001a00c4026804900aa00dc01a80770791013658c89b723c62bfa024c59f080e06a40d893e702fe020c05283c91d21006e00d800b000600a4a2181f500e1) (ReplayFast.packedGroup 4 0x10006014c82981fb1e6e0014006817b0afa0be2002c0530002001400190531e6e02c476a81fb0a1621a40e0904d0a7240ec0b785650246415421392fd208d00160008003004100060038001000a007c1118f99003e001400485cb0019002621680090002001400f800f05fe0044005800c8023003c002801f10d2088c7598f9f1f323e4c2b283d30245003e00a8005007a007c005c2231f3e3e641ec865305bd0026000800910d20d2c00a8005003e000c00b800b06f2188c38b87d10dae194c03e84db044616141e98f928017000c18740098a7e007c7c28567000a003401e801f0a7e23340f989628003001429f8003120e001c03d8a7b0afa4ffc005838b00020814004800f001a4a1c0c888cd0e6a00f41c9928f081e084400c81a9007e387c02e80d8801f49b403d853f00220d2c0e08023002a006c9688609100a076a004c009000a05ec216800c8003002c29f8007000629ec9ff926d120e437c121829309e2138400085f104160e2c86f84e924da01ec1358275081241a40d881c11b2e2c2c01740018a7e001c93690df000601ec058800b09d2158c2be8005003e004c17f8c750e361c5c378876b0fa20004011800d130623341c990d32139000600f80030a7e005c1e585850002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28015 : (runProg 6 (evenMask 217) (s28015,get4 s28015 0) p28015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h82 h84 h86 h88 h96 h104 h106 h108 h110 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7727 u110 110),(R u1 Z5 1)⟩,⟨(R u84 Z953 84),Z4912,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2024 u104 104),(R Z5958 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6839 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1338 u82 82),Z5134,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2304,Z6166,Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z6991,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z497,Z4468,Z497,Z497⟩,⟨(R u22 Z1509 22),(R (R Z5533 u26 26) u96 96),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),Z6464,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z7227 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z695,Z4714,Z695,Z695⟩,⟨Z1812,(R Z5713 u96 96),Z1812,Z1812⟩,⟨Z2753,(R (R Z6648 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3682,(R Z7440 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3992 u72 72) u87 87),(R Z7765 u110 110),(R u65 Z30 65)⟩,⟨(R u22 Z1082 22),Z4981,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6006 u68 68),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3107 108),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z295 u72 72),Z4186,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,Z5156,Z1382,Z1382⟩,⟨Z2357,(R (R Z6218 u82 82) u110 110),Z2357,Z2357⟩,⟨(R u127 Z3258 127),(R Z7042 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5555 u26 26),Z1553,Z1553⟩,⟨Z2594,Z6526,Z2594,Z2594⟩,⟨Z3500,(R Z7255 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),(R Z4758 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1873,(R Z5748 u96 96),Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R (R Z6714 u68 68) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,(R Z7484 u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4034 u72 72),Z7805,(R u65 Z68 65)⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6066,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4366 u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1424,(R (R Z5421 u26 26) u87 87),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6299,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4570,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z6572,Z2655,Z2655⟩,⟨Z3572,(R (R Z7287 u82 82) u110 110),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4828 u72 72),Z758,Z758⟩,⟨Z1918,Z5784,Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3774,Z7641,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4088,(R Z7851 u110 110),(R Z162 u20 20)⟩,⟨Z1285,(R Z5093 u87 87),Z1285,Z1285⟩,⟨(R u108 Z2275 108),Z6122,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3201,(R Z6942 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),(R Z4418 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R Z5504 u87 87),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6406,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,Z7171,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z648 79),Z4634,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1758 106),(R Z5661 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u120 (R u84 Z2692 84) 120),Z6618,(R u120 (R u84 Z2692 84) 120),(R u120 (R u84 Z2692 84) 120)⟩,⟨Z3620,(R (R Z7370 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4867 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1956,Z5828,Z1956,Z1956⟩,⟨(R u106 Z3003 106),(R Z6778 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3854,(R Z7683 u110 110),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3903,Z7731,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4920,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,(R Z5970 u68 68),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R (R Z6844 u68 68) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R Z4148 u96 96),Z247,Z247⟩,⟨Z1343,(R Z5140 u96 96),Z1343,Z1343⟩,⟨Z2321,(R Z6190 u82 82),Z2321,Z2321⟩,⟨(R u63 Z3244 63),Z7003,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4476,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1516,(R (R Z5538 u26 26) u96 96),Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6470,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R (R Z7234 u82 82) u110 110),Z3460,Z3460⟩⟩,⟨⟨Z709,Z4730,Z709,Z709⟩,⟨Z1817,(R Z5719 u96 96),Z1817,Z1817⟩,⟨(R u120 Z2782 120),(R Z6658 u110 110),(R u120 Z2782 120),(R u120 Z2782 120)⟩,⟨Z3697,(R (R Z7446 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,(R Z4000 u72 72),(R (R Z7776 u40 40) u104 104),Z35⟩,⟨(R u22 Z1086 22),Z5001,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2171 106),(R Z6024 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3113 108),(R (R Z6870 u68 68) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4320 u87 87),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1390,Z5163,Z1390,Z1390⟩,⟨Z2364,(R Z6226 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7047 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4532 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5573 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6538,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,(R Z7262 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),(R Z4766 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z6721 u68 68),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩,⟨Z3756,Z7586,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4046 u72 72),(R (R Z7821 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R Z1257 u26 26),Z5025,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2219 108),(R (R Z6075 u40 40) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3166 127),Z6917,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4378 u26 26) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u84 Z1435 84),(R (R Z5454 u87 87) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6312,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3319,Z7139,Z3319,Z3319⟩⟩,⟨⟨(R u108 Z607 108),Z4584,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u20 20),Z6578,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3585,(R Z7291 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4849 u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5792,Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3799,Z7650,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4104,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1317,(R Z5106 u26 26),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6136,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3212,Z6960,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),(R Z4426 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z5512 u26 26),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨(R u49 Z2713 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3637,(R (R Z7382 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5856,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u106 Z3007 106),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3863,Z7694,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R Z7737 u110 110),(R u65 Z22 65)⟩,⟨(R u22 Z1027 22),(R Z4957 u87 87),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2104 u42 42),(R Z5992 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3073,(R Z6850 u68 68),Z3073,Z3073⟩⟩,⟨⟨Z262,Z4160,Z262,Z262⟩,⟨Z1361,(R Z5146 u96 96),Z1361,Z1361⟩,⟨(R Z2343 u110 110),(R Z6198 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3250 127),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1536,(R Z5543 u26 26),Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z6490,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z7244 u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R Z720 u110 110),(R Z4738 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1828,(R Z5724 u96 96),Z1828,Z1828⟩,⟨(R Z2804 u86 86),Z6670,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3704,Z7458,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u72 72) u96 96),(R (R Z7781 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u22 Z1096 22),(R Z5008 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6042,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3124,(R (R Z6894 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4328 u87 87) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1400,Z5182,Z1400,Z1400⟩,⟨(R Z2371 u42 42),Z6256,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3268 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z573,(R Z4540 u96 96),Z573,Z573⟩,⟨(R Z1628 u24 24),(R Z5579 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z6546,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R Z7270 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4809 u72 72) u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,Z5760,Z1899,Z1899⟩,⟨Z2912,(R Z6733 u68 68),Z2912,Z2912⟩,⟨Z3761,(R (R (R Z7614 u40 40) u104 104) u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u87 87),(R (R (R Z7829 u40 40) u104 104) u110 110),(R u65 Z126 65)⟩,⟨Z1264,Z5047,Z1264,Z1264⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z3189,(R (R Z6925 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z414 1),(R Z4392 u26 26),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z5463 u87 87) u96 96),Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6323 u40 40) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3325,(R (R Z7152 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z4604,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u42 42),Z5621,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2679 120),Z6594,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3595,Z7296,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4857 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z6760 u68 68) u82 82) u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3813,(R (R Z7660 u40 40) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1324,(R Z5114 u26 26),Z1324,Z1324⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6143 u40 40) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3221,Z6973,Z3221,Z3221⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4440,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1496,(R Z5522 u26 26),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6442,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z7191 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z678,Z4688,Z678,Z678⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,Z7423,Z3647,Z3647⟩⟩,⟨⟨Z917,(R Z4881 u72 72),Z917,Z917⟩,⟨(R Z1975 u110 110),Z5868,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3013,(R (R Z6814 u68 68) u110 110),Z3013,Z3013⟩,⟨Z3874,(R (R Z7705 u40 40) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u72 72),(R (R Z7751 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z4969 u26 26),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2110 106),(R Z6000 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3094 u44 44),(R (R (R Z6856 u40 40) u68 68) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z269,Z4174,Z269,Z269⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨Z2350,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3254 127),Z7024,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4510,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1549 u96 96),(R Z5550 u26 26),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2572 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7249 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),(R Z4747 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1852 108),(R Z5739 u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z2826 63),Z6702,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u72 72),(R (R (R Z7799 u40 40) u104 104) u110 110),(R u1 Z43 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5013,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2203,Z6054,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R Z6902 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4340 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5188,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6268 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z7118,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4552 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,(R Z5586 u26 26),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4817 u26 26) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,Z5767,Z1906,Z1906⟩,⟨(R u113 Z2940 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3765,Z7633,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),Z7840,(R u65 Z130 65)⟩,⟨Z1274,Z5053,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6104 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3197,Z6934,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z424 1),(R Z4406 u26 26),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,(R Z5475 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6338,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R (R Z7157 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),Z4618,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1749 106),(R Z5653 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2685 120),(R (R Z6604 u40 40) u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3616,(R (R Z7346 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z788 79),(R Z4862 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1941,Z5812,Z1941,Z1941⟩,⟨(R u106 Z2994 106),(R Z6768 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3843,(R (R Z7671 u40 40) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4132 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1333,Z5126,Z1333,Z1333⟩,⟨(R u108 Z2293 108),(R Z6156 u110 110),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3227 u110 110),(R (R Z6985 u40 40) u104 104),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z488,Z4454,Z488,Z488⟩,⟨(R u22 Z1502 22),(R Z5528 u26 26),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z6454,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7199 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z691,Z4702,Z691,Z691⟩,⟨Z1798,(R Z5708 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,Z7432,Z3666,Z3666⟩⟩,⟨⟨(R Z940 u20 20),(R Z4897 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,(R (R Z5927 u40 40) u104 104),Z1990,Z1990⟩,⟨(R u63 Z3037 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3879,(R (R Z7715 u40 40) u104 104),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7728 u110 110),(R u1 Z9 1)⟩,⟨(R Z969 u87 87),Z4916,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2025 u104 104),(R (R Z5962 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6840 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4142,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1339 u82 82),Z5137,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2314,(R Z6172 u82 82),Z2314,Z2314⟩,⟨(R u63 Z3235 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4470 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1510,(R (R Z5534 u26 26) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R Z7228 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z702,Z4716,Z702,Z702⟩,⟨Z1813,(R Z5715 u96 96),Z1813,Z1813⟩,⟨(R u22 Z2773 22),(R (R Z6650 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3683,Z7441,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3994 u26 26) u72 72),Z7767,(R u65 Z31 65)⟩,⟨(R u22 Z1083 22),Z4982,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6014 u68 68) u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3109 108),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4188,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1387,Z5159,Z1387,Z1387⟩,⟨Z2358,(R (R Z6220 u82 82) u110 110),Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z7043 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4522 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5557 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6530,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R Z7256 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4759 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1879,(R Z5749 u96 96),Z1879,Z1879⟩,⟨(R u127 Z2849 127),(R Z6716 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7567,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4036 u72 72),Z7816,(R u65 Z70 65)⟩,⟨Z1247,Z5020,Z1247,Z1247⟩,⟨Z2215,Z6068,Z2215,Z2215⟩,⟨(R u127 Z3163 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4368 u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u84 Z1428 84),(R (R Z5422 u26 26) u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6303,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7133 u110 110),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4572,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2661,(R (R Z6574 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3575,(R (R Z7288 u82 82) u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),(R Z4834 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,Z5785,Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3793,Z7642,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,Z7852,(R Z164 u20 20)⟩,⟨Z1286,(R Z5103 u26 26),Z1286,Z1286⟩,⟨(R u108 Z2277 108),Z6128,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3203,Z6943,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),(R Z4420 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,(R Z5508 u87 87),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7173 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),Z4636,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1761,(R Z5662 u96 96),Z1761,Z1761⟩,⟨Z2700,Z6622,Z2700,Z2700⟩,⟨Z3632,(R (R Z7377 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4870 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1957,Z5831,Z1957,Z1957⟩,⟨Z3004,(R Z6782 u68 68),Z3004,Z3004⟩,⟨Z3858,Z7689,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3915 u87 87),Z7732,(R u65 Z19 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z4952 u26 26) u87 87),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2083,(R Z5972 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6847 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z256,Z4152,Z256,Z256⟩,⟨Z1344,(R Z5142 u96 96),Z1344,Z1344⟩,⟨Z2338,(R Z6192 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z7005 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4478,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u22 Z1520 22),(R (R Z5540 u26 26) u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2548 49),Z6472,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7236 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z711,Z4732,Z711,Z711⟩,⟨Z1818,(R Z5720 u96 96),Z1818,Z1818⟩,⟨(R u120 Z2790 120),Z6662,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3699,Z7450,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u72 72),(R (R (R Z7778 u40 40) u104 104) u110 110),(R u1 Z36 1)⟩,⟨(R u22 Z1093 22),(R Z5002 u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2172 106),Z6030,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3116 108),(R Z6872 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z300,(R Z4322 u87 87),Z300,Z300⟩,⟨Z1392,Z5164,Z1392,Z1392⟩,⟨Z2368,(R Z6230 u82 82),Z2368,Z2368⟩,⟨Z3264,(R (R Z7049 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨Z562,(R Z4534 u96 96),Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5575 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z7263 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),(R Z4767 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨(R u120 (R u88 Z2900 88) 120),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u120 (R u88 Z2900 88) 120),(R u120 (R u88 Z2900 88) 120)⟩,⟨Z3758,(R (R Z7590 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u72 72),(R (R Z7822 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1259 u26 26),Z5027,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2223 108),(R (R Z6076 u40 40) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3175,Z6919,Z3175,Z3175⟩⟩,⟨⟨Z406,(R (R Z4380 u26 26) u96 96),Z406,Z406⟩,⟨Z1436,(R (R Z5455 u87 87) u96 96),Z1436,Z1436⟩,⟨(R (R Z2476 u40 40) u44 44),Z6314,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z610 108),Z4590,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨(R (R Z2672 u20 20) u56 56),Z6580,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,⟨Z3589,(R Z7292 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4850 u72 72) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,⟨Z2961,(R (R Z6756 u68 68) u82 82),Z2961,Z2961⟩,⟨Z3800,(R (R Z7653 u40 40) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4106,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1318,(R Z5110 u26 26),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6138,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3214,(R (R Z6964 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R Z4428 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R Z5517 u26 26),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6428,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7184 u82 82) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),Z4676,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1774,Z5674,Z1774,Z1774⟩,⟨(R u49 Z2719 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,Z7411,Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5859,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u106 Z3008 106),(R (R Z6789 u68 68) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3864,Z7695,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R (R Z7741 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u22 Z1032 22),(R Z4962 u87 87),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2105 u42 42),(R Z5994 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3082,(R (R Z6852 u68 68) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u22 Z263 22),Z4168,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1364,(R Z5147 u96 96),Z1364,Z1364⟩,⟨(R Z2344 u110 110),(R Z6200 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3251 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4498,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1545,(R Z5545 u26 26),Z1545,Z1545⟩,⟨(R u113 Z2568 113),Z6492,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,(R Z7245 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4740 u72 72) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1834,(R Z5728 u96 96),Z1834,Z1834⟩,⟨Z2806,(R Z6690 u110 110),Z2806,Z2806⟩,⟨Z3706,(R (R Z7461 u40 40) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u72 72),Z7785,(R u1 Z40 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5010 u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u106 Z2182 106),Z6043,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3127 63),(R Z6897 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4332 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨(R Z2373 u42 42),Z6264,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3270 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z576,(R Z4546 u96 96),Z576,Z576⟩,⟨Z1629,(R Z5580 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6548,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4811 u72 72) u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,Z5762,Z1900,Z1900⟩,⟨(R u49 Z2920 49),(R Z6737 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3762,(R (R Z7615 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u26 26),(R (R Z7830 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1265,Z5049,Z1265,Z1265⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨Z3194,Z6926,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R Z4400 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z5464 u87 87),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R (R Z6324 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),Z4606,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,Z5623,Z1735,Z1735⟩,⟨(R u120 (R u84 Z2680 84) 120),Z6600,(R u120 (R u84 Z2680 84) 120),(R u120 (R u84 Z2680 84) 120)⟩,⟨Z3613,Z7305,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4858 u72 72) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,Z5807,Z1932,Z1932⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6761 u68 68) u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3823,(R (R Z7667 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1326,(R Z5116 u96 96),Z1326,Z1326⟩,⟨(R u108 Z2285 108),(R (R Z6144 u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3224 u110 110),(R (R Z6975 u40 40) u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4448,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1497,(R Z5523 u26 26),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6444,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7192 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨Z1789,Z5703,Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3654,Z7424,Z3654,Z3654⟩⟩,⟨⟨Z934,(R Z4890 u72 72),Z934,Z934⟩,⟨(R (R Z1976 u104 104) u110 110),Z5871,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3018,(R Z6818 u68 68),Z3018,Z3018⟩,⟨Z3875,(R Z7708 u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u72 72),(R (R Z7752 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),(R Z4970 u26 26),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2115 106),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),(R (R Z6859 u68 68) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z282,Z4176,Z282,Z282⟩,⟨Z1371,Z5152,Z1371,Z1371⟩,⟨Z2351,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3255 127),(R Z7031 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4512,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5551 u26 26),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2573 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R Z4749 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z1858 108),(R Z5742 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6706,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3721,(R (R Z7471 u40 40) u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u72 72),(R (R Z7800 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1150 u24 24),Z5015,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2210 u44 44),Z6058,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6905 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4350 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5189,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6272,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7121 u40 40) u104 104),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4556,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6564,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4822 u26 26) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5779,Z1911,Z1911⟩,⟨(R u113 Z2943 113),(R Z6746 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3769,(R (R Z7636 u40 40) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4080 u96 96),Z7841,(R Z139 u68 68)⟩,⟨Z1280,Z5056,Z1280,Z1280⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6112,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3198,Z6935,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z426 1),(R Z4408 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z5477 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6342,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),Z4620,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1752 106),(R Z5654 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u120 (R u84 Z2686 84) 120),Z6606,(R u120 (R u84 Z2686 84) 120),(R u120 (R u84 Z2686 84) 120)⟩,⟨Z3617,Z7351,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z791 79),(R Z4863 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1942,Z5813,Z1942,Z1942⟩,⟨Z2995,(R Z6769 u68 68),Z2995,Z2995⟩,⟨Z3847,(R (R Z7672 u40 40) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4134 u26 26),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1335 u82 82),(R Z5127 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨(R Z3228 u110 110),(R Z6988 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z491,Z4456,Z491,Z491⟩,⟨Z1503,(R Z5530 u26 26),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6456,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z7200 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z692,Z4704,Z692,Z692⟩,⟨Z1800,(R Z5709 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R (R Z6645 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,Z7434,Z3668,Z3668⟩⟩,⟨⟨(R Z941 u20 20),(R Z4900 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),Z5943,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),(R (R Z6835 u68 68) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3880,(R (R Z7716 u40 40) u104 104),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R Z7729 u110 110),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4917,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2027 u104 104),(R (R Z5964 u68 68) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4144,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1340 u82 82),(R Z5138 u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2318,(R Z6174 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3237 63),Z6999,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4472 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u22 Z1514 22),(R (R Z5536 u26 26) u96 96),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7229 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z705,Z4718,Z705,Z705⟩,⟨Z1814,(R Z5716 u96 96),Z1814,Z1814⟩,⟨(R Z2774 u56 56),(R (R Z6651 u40 40) u104 104),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3684,Z7442,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u26 26) u72 72),(R (R Z7769 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u22 Z1084 22),Z4987,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6018 u68 68),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3110,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4314 u26 26) u87 87),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1388,Z5160,Z1388,Z1388⟩,⟨Z2362,(R Z6222 u82 82),Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R Z7045 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4524 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5558 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6534,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z742 79),(R Z4762 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1880,(R Z5752 u96 96),Z1880,Z1880⟩,⟨(R u120 (R u88 Z2889 88) 120),(R Z6719 u68 68),(R u120 (R u88 Z2889 88) 120),(R u120 (R u88 Z2889 88) 120)⟩,⟨Z3745,(R (R Z7571 u40 40) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4042 u72 72),(R (R (R Z7819 u40 40) u104 104) u110 110),(R (R Z87 u68 68) u82 82)⟩,⟨Z1248,Z5023,Z1248,Z1248⟩,⟨(R u108 Z2217 108),Z6070,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),(R Z6914 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4374 u26 26),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u84 Z1429 84),(R (R Z5427 u26 26) u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6306,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨Z603,Z4574,Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5611,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2669 u20 20) u56 56),(R (R Z6575 u40 40) u104 104),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3578,(R (R Z7289 u82 82) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),(R Z4836 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,Z5788,Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3794,(R (R Z7645 u40 40) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4098,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1287,(R (R Z5104 u26 26) u96 96),Z1287,Z1287⟩,⟨(R u108 Z2278 108),Z6130,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R (R Z5510 u26 26) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6412,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R Z7177 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),Z4644,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5663,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R (R (R Z7379 u40 40) u104 104) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4871 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1960,Z5834,Z1960,Z1960⟩,⟨(R u106 Z3005 106),(R Z6783 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3860,(R (R Z7690 u40 40) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3942,Z7733,(R u65 Z20 65)⟩,⟨Z1023,(R Z4953 u87 87),Z1023,Z1023⟩,⟨Z2095,(R Z5984 u68 68),Z2095,Z2095⟩,⟨Z3068,(R Z6848 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u22 Z259 22),Z4154,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1349,(R Z5143 u96 96),Z1349,Z1349⟩,⟨Z2341,(R Z6194 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4482,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1532,(R (R Z5541 u26 26) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2549 49),Z6482,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7238 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z714,(R Z4733 u72 72),Z714,Z714⟩,⟨Z1821,(R Z5721 u96 96),Z1821,Z1821⟩,⟨(R u120 Z2791 120),Z6666,(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3701,Z7451,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4004 u72 72),(R (R Z7779 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u22 Z1094 22),(R Z5003 u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6034 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3117 108),(R (R Z6879 u68 68) u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4324 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨(R Z2369 u42 42),(R Z6232 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3265 63),(R Z7050 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z565,(R Z4536 u96 96),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5576 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4803 u72 72) u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,Z5757,Z1896,Z1896⟩,⟨(R u120 (R u88 Z2903 88) 120),(R (R Z6727 u68 68) u110 110),(R u120 (R u88 Z2903 88) 120),(R u120 (R u88 Z2903 88) 120)⟩,⟨Z3759,(R Z7593 u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u1 Z92 1)⟩,⟨(R Z1260 u26 26),Z5028,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2224 108),Z6078,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3177,Z6921,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z408 1),(R Z4384 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1440 84),(R (R Z5456 u87 87) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2477 u44 44),Z6318,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3323,Z7149,Z3323,Z3323⟩⟩,⟨⟨(R Z612 u68 68),Z4592,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1724,Z5619,Z1724,Z1724⟩,⟨(R (R Z2673 u20 20) u56 56),(R Z6586 u110 110),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4854 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1929,Z5802,Z1929,Z1929⟩,⟨Z2965,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2965,Z2965⟩,⟨Z3810,Z7654,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4108,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1320,(R Z5111 u26 26),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6140,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3216,Z6971,Z3216,Z3216⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨Z1494,(R Z5519 u26 26),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R Z6434 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z7189 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z669,Z4678,Z669,Z669⟩,⟨Z1782,Z5676,Z1782,Z1782⟩,⟨(R u113 Z2727 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,Z7412,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4877 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1973 u104 104),Z5864,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6791 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3866,Z7696,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3971,(R (R Z7748 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4966 u26 26),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2107 u42 42),(R Z5996 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R Z6854 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u22 Z264 22),Z4170,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1366,Z5148,Z1366,Z1366⟩,⟨(R Z2345 u110 110),(R Z6202 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4500,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5546 u26 26),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),Z6494,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,(R Z7246 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z722 u110 110),(R Z4741 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5731 u96 96),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2821 63),(R Z6694 u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3716,Z7466,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u72 72),Z7786,(R u1 Z41 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5011 u96 96),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6050,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3128 63),Z6898,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4334 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2401,(R (R Z6266 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z7107,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z579,(R Z4548 u96 96),Z579,Z579⟩,⟨(R Z1630 u24 24),(R Z5582 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6554 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,Z5764,Z1901,Z1901⟩,⟨(R u49 Z2921 49),(R Z6738 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,(R (R Z7617 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R (R Z7831 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1268,Z5050,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6098,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3195,(R Z6928 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),(R Z4402 u26 26),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1468,(R Z5469 u87 87),Z1468,Z1468⟩,⟨(R u49 Z2511 49),Z6326,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R (R Z7155 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),Z4608,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1736 u42 42),Z5648,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2682 84),(R (R Z6602 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3614,Z7332,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z768 15),(R Z4859 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1933,Z5809,Z1933,Z1933⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6762 u68 68) u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3830,(R (R (R Z7669 u40 40) u104 104) u110 110),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4120,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1327,Z5117,Z1327,Z1327⟩,⟨(R u108 Z2287 108),Z6148,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3225,Z6980,Z3225,Z3225⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4450,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1499,(R Z5524 u26 26),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6446,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z7427 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z935,(R Z4892 u72 72),Z935,Z935⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R (R Z6822 u40 40) u68 68) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3876,(R (R Z7712 u40 40) u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u72 72),(R (R Z7753 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z1075 u87 87),(R Z4975 u26 26),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2116 106),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3100 108),(R Z6861 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z291,Z4182,Z291,Z291⟩,⟨Z1375,Z5153,Z1375,Z1375⟩,⟨Z2352,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z7033 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4514 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1551 u86 86),(R Z5553 u26 26),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2575 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R (R Z7253 u82 82) u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4754 u26 26) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5743 u96 96),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6710,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3722,(R (R Z7472 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u72 72),(R (R Z7801 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),Z5016,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2211 u44 44),Z6062,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6906 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,(R Z4354 u87 87),Z354,Z354⟩,⟨(R u84 Z1422 84),Z5192,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6292,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7124 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4560,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6566,Z2645,Z2645⟩,⟨Z3560,(R Z7280 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4824 u26 26) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,Z5781,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3771,Z7637,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z146,Z4084,(R Z7849 u110 110),Z146⟩,⟨Z1282,(R (R Z5091 u87 87) u96 96),Z1282,Z1282⟩,⟨(R u108 Z2273 108),Z6118,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3199,Z6936,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),(R Z4414 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R Z5479 u87 87),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z6346,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7168 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),Z4628,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1753 106),(R Z5658 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2688 84),Z6608,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3618,(R (R Z7355 u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z4864 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨(R u106 Z2997 106),(R (R (R Z6772 u40 40) u68 68) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3848,Z7676,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4136 u26 26),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1336 u82 82),Z5128,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2300,Z6162,Z2300,Z2300⟩,⟨(R Z3229 u110 110),Z6989,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u106 Z492 106),Z4464,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1504,(R Z5531 u26 26),Z1504,Z1504⟩,⟨Z2541,Z6458,Z2541,Z2541⟩,⟨Z3451,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z693,Z4706,Z693,Z693⟩,⟨Z1801,(R Z5711 u96 96),Z1801,Z1801⟩,⟨(R u113 Z2745 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,Z7436,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z951 84),(R Z4910 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2002 u40 40),(R Z5954 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),(R Z6836 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3881,(R (R Z7717 u40 40) u104 104),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3895 u72 72),Z7730,(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4919,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5968 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6842 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5139 u96 96),Z1341,Z1341⟩,⟨Z2319,(R Z6184 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z502,Z4474,Z502,Z502⟩,⟨(R u22 Z1515 22),(R (R Z5537 u26 26) u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z708,Z4720,Z708,Z708⟩,⟨Z1815,(R Z5717 u96 96),Z1815,Z1815⟩,⟨(R u120 Z2781 120),(R (R Z6652 u40 40) u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3686,Z7444,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u72 72),Z7773,(R u65 Z34 65)⟩,⟨(R u22 Z1085 22),Z4993,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2170 106),(R Z6022 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3111 108),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4316 u26 26) u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1389,Z5161,Z1389,Z1389⟩,⟨Z2363,(R Z6225 u82 82),Z2363,Z2363⟩,⟨(R u127 Z3261 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4530 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5564 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6536,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3527,(R (R Z7261 u82 82) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),(R Z4764 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5753,Z1892,Z1892⟩,⟨(R u120 (R u88 Z2892 88) 120),(R Z6720 u68 68),(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩,⟨Z3746,(R Z7584 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R Z4044 u72 72),(R (R Z7820 u40 40) u104 104),Z88⟩,⟨(R Z1256 u26 26),Z5024,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2218 108),(R (R Z6074 u40 40) u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),(R Z6916 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4376 u26 26),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u84 Z1434 84),(R (R Z5429 u26 26) u87 87),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,Z6310,Z2454,Z2454⟩,⟨Z3318,(R (R Z7138 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z604 108),Z4576,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5613,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2670 u20 20) u56 56),(R (R Z6576 u40 40) u104 104),(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3582,(R Z7290 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z761 15),(R Z4839 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,Z5791,Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3797,(R Z7648 u110 110),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1315,(R Z5105 u26 26),Z1315,Z1315⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6134,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3210,Z6945,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1483,(R Z5511 u26 26),Z1483,Z1483⟩,⟨(R u113 Z2529 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7179 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),Z4646,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z5670,Z1770,Z1770⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R (R Z7381 u40 40) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4872 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1969,Z5853,Z1969,Z1969⟩,⟨Z3006,(R Z6784 u68 68),Z3006,Z3006⟩,⟨Z3861,(R Z7693 u110 110),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R (R Z7734 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),(R Z4956 u87 87),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2096,(R Z5990 u68 68),Z2096,Z2096⟩,⟨Z3071,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u22 Z261 22),Z4158,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1355,(R Z5144 u96 96),Z1355,Z1355⟩,⟨(R Z2342 u110 110),(R Z6196 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3249 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z506,Z4490,Z506,Z506⟩,⟨Z1533,(R Z5542 u26 26),Z1533,Z1533⟩,⟨(R u49 Z2550 49),Z6488,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4737 u26 26) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1822,(R Z5723 u96 96),Z1822,Z1822⟩,⟨(R u120 Z2793 120),Z6668,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3703,(R (R Z7454 u40 40) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u72 72) u96 96),(R (R Z7780 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u22 Z1095 22),(R Z5007 u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6036 u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3119,(R Z6884 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4326 u87 87) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨(R Z2370 u42 42),Z6235,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3267 63),(R Z7051 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z567,(R Z4538 u96 96),Z567,Z567⟩,⟨(R Z1627 u24 24),(R Z5577 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3538,(R (R Z7268 u82 82) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4807 u72 72) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6731 u68 68) u82 82),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3760,(R (R Z7612 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u87 87),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u1 Z104 1)⟩,⟨Z1262,Z5032,Z1262,Z1262⟩,⟨(R u108 Z2225 108),Z6080,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3183,Z6924,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z411 1),(R Z4386 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1443 u96 96),(R (R Z5460 u87 87) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6322 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R Z1733 u42 42),Z5620,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u120 Z2678 120),Z6590,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3594,Z7295,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4855 u72 72) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1930,Z5803,Z1930,Z1930⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6758 u68 68) u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3811,(R Z7656 u110 110),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4114,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,(R Z5113 u26 26),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6142 u40 40) u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3218,Z6972,Z3218,Z3218⟩⟩,⟨⟨Z459,Z4436,Z459,Z459⟩,⟨Z1495,(R (R Z5521 u26 26) u96 96),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6438,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z7190 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z671,Z4680,Z671,Z671⟩,⟨Z1785,Z5678,Z1785,Z1785⟩,⟨(R u113 Z2731 113),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,Z7421,Z3642,Z3642⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4879 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5865,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u106 Z3011 106),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3868,(R (R Z7698 u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u72 72),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z25 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z4968 u26 26) u96 96),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R Z2108 u42 42),(R Z5998 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3092 u44 44),(R Z6855 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u22 Z267 22),Z4172,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1369,Z5149,Z1369,Z1369⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4506,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5547 u26 26),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2570 113),Z6496,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R Z7247 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z723 u110 110),(R Z4742 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u108 Z1846 108),(R Z5738 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2824 63),(R Z6698 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3718,(R (R Z7468 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u72 72),(R (R Z7797 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5012,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6901 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4338 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6267 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z582,(R Z4550 u96 96),Z582,Z582⟩,⟨(R Z1631 u24 24),(R Z5583 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4816 u26 26) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,Z5766,Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3764,Z7621,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R (R Z7832 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1273,Z5052,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6102 u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3196,Z6933,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),(R Z4404 u26 26),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1469,(R Z5471 u87 87),Z1469,Z1469⟩,⟨(R u49 Z2514 49),(R Z6334 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7156 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z632 15),Z4616,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1737 u42 42),Z5649,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 Z2684 120),(R (R Z6603 u40 40) u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3615,Z7343,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z785 79),(R Z4860 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1934,Z5810,Z1934,Z1934⟩,⟨Z2992,(R (R Z6763 u68 68) u82 82),Z2992,Z2992⟩,⟨Z3842,(R (R Z7670 u40 40) u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4130 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5118,Z1330,Z1330⟩,⟨(R u108 Z2288 108),(R Z6154 u110 110),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3226 u110 110),Z6982,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4452,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1500,(R Z5527 u26 26),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6450,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R (R Z7198 u82 82) u110 110),Z3433,Z3433⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨Z1797,Z5707,Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7430 u110 110),Z3665,Z3665⟩⟩,⟨⟨(R Z939 u20 20),(R Z4894 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1989,Z5918,Z1989,Z1989⟩,⟨(R u63 Z3025 63),(R Z6829 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3878,(R (R (R Z7714 u40 40) u104 104) u110 110),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3990 u72 72) u87 87),(R Z7755 u110 110),(R u65 Z29 65)⟩,⟨(R u22 Z1081 22),(R Z4977 u26 26),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2135,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2135,Z2135⟩,⟨Z3101,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4184,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1381,Z5155,Z1381,Z1381⟩,⟨Z2356,(R Z6212 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z7035,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4518 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5554 u26 26),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2593 u82 82),Z6512,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3498,(R Z7254 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4757 u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z5746 u96 96),Z1871,Z1871⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6713 u68 68),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3733,(R (R Z7473 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u72 72),(R (R Z7802 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z5017,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6907 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,(R Z4356 u87 87),Z364,Z364⟩,⟨Z1423,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1423,Z1423⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6298,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7126,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z594,Z4568,Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6568,Z2647,Z2647⟩,⟨Z3561,(R Z7281 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4827 u72 72) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,Z5782,Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3773,(R Z7639 u110 110),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z159,Z4086,(R Z7850 u110 110),Z159⟩,⟨Z1283,(R Z5092 u87 87),Z1283,Z1283⟩,⟨(R u108 Z2274 108),Z6120,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3200,(R (R Z6939 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R Z4416 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,(R Z5486 u87 87),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6402,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),Z4632,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1756 106),(R Z5659 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u120 (R u84 Z2691 84) 120),(R Z6614 u110 110),(R u120 (R u84 Z2691 84) 120),(R u120 (R u84 Z2691 84) 120)⟩,⟨Z3619,Z7369,Z3619,Z3619⟩⟩,⟨⟨Z811,(R Z4866 u72 72),Z811,Z811⟩,⟨Z1944,Z5824,Z1944,Z1944⟩,⟨(R u106 Z3001 106),(R Z6773 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3849,(R Z7682 u110 110),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,Z5129,Z1337,Z1337⟩,⟨Z2302,Z6164,Z2302,Z2302⟩,⟨(R u63 Z3232 63),Z6990,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4466,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u22 Z1508 22),(R (R Z5532 u26 26) u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),Z6462,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R (R Z7223 u82 82) u110 110),Z3452,Z3452⟩⟩,⟨⟨Z694,Z4708,Z694,Z694⟩,⟨Z1808,(R Z5712 u96 96),Z1808,Z1808⟩,⟨Z2750,(R (R Z6647 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3680,(R (R Z7437 u40 40) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u84 Z952 84),Z4911,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R Z5956 u68 68),Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z6837 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3882,Z7721,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28015 ok28015)
