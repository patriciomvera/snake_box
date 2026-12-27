import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s35515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 666609717644263436) (lf 57349)) (node (lf 1269903) (lf 1134986279256686608) (lf 8117540271112959230008) (lf 1269903)) (node (lf 56630687948871) (lf 13422395464) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876133) (lf 1004423674323501094) (lf 1876133) (lf 1876133))) (node (node (lf 5033271307) (lf 3244363) (lf 8117513225325939146764) (lf 5033271307)) (node (lf 90068884478223274941366282) (lf 113255335444504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 105015709261880) (lf 5167996997) (lf 5167996997)) (node (lf 7584211049) (lf 1098983324787834936) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 3391869) (lf 9003001981259928535060) (lf 1204243)) (node (lf 12416491669) (lf 864791188308672556) (lf 12416491669) (lf 12416491669)) (node (lf 64327672078421) (lf 1004393985764278284) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554745) (lf 1004421477716131914) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 13423370312) (lf 846767996390572070) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 9297996782744185028662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 972858889748545556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 765702099425329160) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1204359) (lf 3359023) (lf 6789149493632830849036) (lf 1204359)) (node (lf 10805813393) (lf 927827290380009496) (lf 7969939299124273365052) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 13825065036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 1004418177033715754) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3408215) (lf 9002749779680795328532) (lf 1155085)) (node (lf 25841409253391) (lf 900805692213264412) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 81370235961352) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 990896933999181884) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 6789203550022498926628) (lf 14161436819)) (node (lf 30239992635415) (lf 12885426220) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 891789698409218060) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255266907) (lf 122609640210514) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537319477261) (lf 1135026963804553306) (lf 9002839863767970807850) (lf 33537319477261)) (node (lf 12953559227) (lf 1135007169977679926) (lf 12953559227) (lf 12953559227)) (node (lf 12839352759550854397980) (lf 1004400584444756004) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8657969217) (lf 990885382684229640) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 6789203536828359393292) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 819750793317302296) (lf 9002956971651933814852) (lf 10773348923200854310916)) (node (lf 7047159881) (lf 117661569302606) (lf 7047159881) (lf 7047159881)) (node (lf 1925323) (lf 1004413779524010034) (lf 1925323) (lf 1925323))) (node (node (lf 702640716170477700) (lf 3318163) (lf 7305739396888977145876) (lf 702640716170477700)) (node (lf 1581201) (lf 9297996768450533867548) (lf 1581201) (lf 1581201)) (node (lf 1513271052682756168) (lf 107764957872136) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 139104933028069) (lf 1004421477313478724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 95662008287276) (lf 9002839860469435924516) (lf 5838675991)) (node (lf 1515577) (lf 136347495596076) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 122604942589964) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889558077) (lf 1098999268176199772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121508719730843) (lf 7379400270195359711248) (lf 9002839868166017318962) (lf 121508719730843)) (node (lf 1564859) (lf 927843783457488954) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 1004418176631062564) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 945859281344233480) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 8117414146134136815628) (lf 4764852231)) (node (lf 1368229) (lf 105558217064472) (lf 990907373722501202) (lf 1368229)) (node (lf 50033081278475) (lf 9150566962934502342742) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3178869) (lf 7969876226739257507860) (lf 11745222791)) (node (lf 16308986035) (lf 981870486714220572) (lf 16308986035) (lf 16308986035)) (node (lf 1089990970954113218) (lf 120959097602056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 972886383981690950) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 138549404860460) (lf 9002920925262728740900) (lf 31337759285257)) (node (lf 33539064487979) (lf 102266258800686) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 860290892853379092) (lf 1794139) (lf 1794139)) (node (lf 16980549821) (lf 76972793364488) (lf 16980549821) (lf 16980549821))) (node (node (lf 8117414157133615890572) (lf 9150404794865009737744) (lf 7453367412465659838520) (lf 8117414157133615890572)) (node (lf 1630403) (lf 9298059838636526469184) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 860288695038050342) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1098989367538040840) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3326245) (lf 6567779557548658819084) (lf 548869)) (node (lf 1564823) (lf 113259361976336) (lf 9003002001051137835064) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 113263120072776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1099000915765919782) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3178833) (lf 972854492306014220) (lf 5033517067)) (node (lf 837765199679471754) (lf 688152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 122608834625599) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 882808887433527356) (lf 2105585) (lf 2105585))) (node (node (lf 5570207763) (lf 3539325) (lf 6936723459416915230756) (lf 5570207763)) (node (lf 16443220133) (lf 1116992771199516716) (lf 16443220133) (lf 16443220133)) (node (lf 64327403610133) (lf 860285394758287372) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641107641) (lf 111057654505546) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627475) (lf 138549404860492) (lf 9002893904764476096550) (lf 12550627475)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 882795691481792520) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3506479) (lf 8117315066942334484492) (lf 1335435)) (node (lf 1335331) (lf 1116978477548142616) (lf 972880880585080892) (lf 1335331)) (node (lf 57729259987013) (lf 136347495596108) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 1004423674591936554) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143965709) (lf 3178841) (lf 7453232284685629177876) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 1116978477548273692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 90166329114632) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 122608163815484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 1134996725959720976) (lf 7453286336677250744356) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 13422362668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1004413776973873164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 990910678095855704) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 702640708586242064) (lf 846770195413827626) (lf 51131384569877)) (node (lf 139100906021021) (lf 136351656640566) (lf 139100906021021) (lf 139100906021021)) (node (lf 16913244378) (lf 1004406082002976804) (lf 16913244378) (lf 16913244378)) (node (lf 17249018097) (lf 846777889042399240) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 6936804511016068513804) (lf 11074117765)) (node (lf 1876133) (lf 837769590141796376) (lf 990899677141106756) (lf 1876133)) (node (lf 119310502125765) (lf 138552290541646) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250187) (lf 972875382422962226) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3228003) (lf 8117396136133673811988) (lf 85771571798148)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 1513271052548505616) (lf 108858027065352) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1135043461982863588) (lf 107764958167108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 102259078152236) (lf 846766896878944292) (lf 5838659591)) (node (lf 66524816023577) (lf 14630469676) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426865689) (lf 1099000914021089292) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658288700) (lf 134148204068959) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 9150287701274697891856) (lf 9002902918560800620594) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 1116994970223018042) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 990896932388569124) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1098981670956531720) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 7453367388276404027404) (lf 13355835527)) (node (lf 12349391012) (lf 1135012667535654936) (lf 9003002018643323879512) (lf 12349391012)) (node (lf 99739700883462732043010058) (lf 131956025983066) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 909832140437930040) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3342709) (lf 9002902902068126203924) (lf 1187857)) (node (lf 12416606373) (lf 1134992876326518812) (lf 12416606373) (lf 12416606373)) (node (lf 8929206034056095482002) (lf 6980100104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 864791194952532022) (lf 972867686445547556) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 9298023799943902789678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 882786897200971796) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 765693303332175880) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 105562780467216) (lf 882806689014251576) (lf 221207)) (node (lf 46734412161093) (lf 1135012667535753280) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 882810541465698342) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 990910671452045320) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7305649320498383061004) (lf 155659)) (node (lf 8191210140627507527822) (lf 117657408552976) (lf 882808888037507132) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 1117002666804412488) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 860290894329774122) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3293521) (lf 1098955282677825548) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755149) (lf 120959097626716) (lf 6241755149) (lf 6241755149)) (node (lf 7986896947) (lf 909832140706365500) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 3441023) (lf 6789167521225479897124) (lf 10134659219)) (node (lf 1098981675520901284) (lf 102259682132012) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 64327135043605) (lf 1004403881369075724) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812229816) (lf 972892981051457618) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 119857706909780) (lf 9002956955159259398182) (lf 14698373275)) (node (lf 68723570860061) (lf 9150485880549023481910) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 1098983322371915796) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 1098968476816801800) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3277107) (lf 6936741460621285212172) (lf 1089541)) (node (lf 417827) (lf 105557411594264) (lf 1098981670956892220) (lf 417827)) (node (lf 57730333745223) (lf 14630469708) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960523) (lf 860290894866645042) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 3293529) (lf 6936741465019331723284) (lf 42334217805837)) (node (lf 11745419407) (lf 100066027552796) (lf 11745419407) (lf 11745419407)) (node (lf 5302231057) (lf 105014769303560) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582389332) (lf 1004411581708681284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 138549404860440) (lf 9002812838871671652388) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 117653516156972) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 972882532268441612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 118754235899992) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 900799095143333904) (lf 9002902914162754109482) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 864793388674187322) (lf 16980091037) (lf 16980091037)) (node (lf 138553297944732) (lf 891817740586237988) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 945857082320945160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 7748461250260765179916) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 12214255640) (lf 990900776652734534) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 1117012562409111636) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980517093) (lf 122607492726834) (lf 16980517093) (lf 16980517093))) (node (node (lf 3154239499) (lf 3211625) (lf 7305757411287486660628) (lf 3154239499)) (node (lf 11289668611578869858322) (lf 109961632350236) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033618214931) (lf 122609103093768) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1098986069003329604) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 5100822572) (lf 7969876235535350530084) (lf 12282159239)) (node (lf 1515703) (lf 16912449580) (lf 1515703) (lf 1515703)) (node (lf 12691900403601495359512) (lf 860278798225293332) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980599029) (lf 747674506507681800) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506572181645) (lf 900799095143497744) (lf 1098976173398753330) (lf 121506572181645)) (node (lf 12953559225) (lf 131953878499386) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 90166933577764) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 990899676335603720) (lf 3457291) (lf 3457291)))) (node (node (node (lf 891803995751956615) (lf 3162439) (lf 9002893890470824935436) (lf 891803995751956615)) (node (lf 58827026571307) (lf 13422362648) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 138554572243056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 1004418177973239864) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3424633) (lf 7969939277134040809492) (lf 18143082815497)) (node (lf 12685041813) (lf 136349911810076) (lf 12685041813) (lf 12685041813)) (node (lf 48933972369429) (lf 134155384815624) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 122608834904134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 12482723875) (lf 1098968476817358884) (lf 1269787)) (node (lf 138001394393267) (lf 11677630510) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 1004411578487455764) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 882786895388639240) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 109960827043856) (lf 8117459206319666413624) (lf 778263)) (node (lf 97926681115941660810297348) (lf 1135012667535818816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 1098999263142838280) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8117306059743079727116) (lf 1138821)) (node (lf 4362346525) (lf 138548129792016) (lf 7969903270327254335548) (lf 4362346525)) (node (lf 118211393151111) (lf 131954818023496) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 891817740988891178) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3227987) (lf 7453223277486374420500) (lf 11476885643)) (node (lf 33538124849165) (lf 16912449560) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214671) (lf 76972189384712) (lf 5302214671) (lf 5302214671)) (node (lf 16846332147) (lf 1004418178241675324) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 79167186206736) (lf 7969759141945038684196) (lf 12013723795)) (node (lf 1098981675520786580) (lf 1135009369000722476) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103367511432038939215151126) (lf 882810539720867852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 990907373118521426) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 138549404860500) (lf 7231952432688632627242) (lf 51129237069845)) (node (lf 68723570745373) (lf 927841584434233398) (lf 68723570745373) (lf 68723570745373)) (node (lf 51132995575837) (lf 1004393987374891044) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 828755793682972680) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 7969759128750899150860) (lf 4630585349)) (node (lf 1466531) (lf 360472) (lf 8117477227315245695044) (lf 1466531)) (node (lf 4899512329) (lf 963883575726997582) (lf 4899512329) (lf 4899512329)) (node (lf 7181262891) (lf 891817741525762098) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 7969795161945964691476) (lf 81000834017453136196747268)) (node (lf 1581231) (lf 837755297698627612) (lf 1581231) (lf 1581231)) (node (lf 7583932489) (lf 122607894986760) (lf 7583932489) (lf 7583932489)) (node (lf 13724936103172250566740) (lf 945863686705791044) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237015) (lf 89620667269148) (lf 7453313358275015016484) (lf 1237015)) (node (lf 9076653869361651925158) (lf 138546787221548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 990868890211549196) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298289549712696230074) (lf 1099000919121363032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 9663873040) (lf 990885383489945642) (lf 103914386186389)) (node (lf 516155) (lf 109963645616186) (lf 516155) (lf 516155)) (node (lf 778327) (lf 909817291058266148) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 1098979471933243400) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 9002839847275296391180) (lf 1543577607)) (node (lf 15503581351) (lf 12482723864) (lf 1098989367538286666) (lf 15503581351)) (node (lf 50033081294923) (lf 16912449620) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913400042) (lf 1099000916571226162) (lf 16913400042) (lf 16913400042))) (node (node (lf 9731956871) (lf 3285391) (lf 8117414150532183326740) (lf 9731956871)) (node (lf 12550856883) (lf 981870486714155036) (lf 12550856883) (lf 12550856883)) (node (lf 102158438020455122562727954) (lf 118760074313736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1335340) (lf 8117459195324550135844) (lf 13745439023113)) (node (lf 16711688377) (lf 7084369475098456277038) (lf 16711688377) (lf 16711688377)) (node (lf 16644776150) (lf 860285395295158292) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719069) (lf 882782497342062600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 7969840217733447778360) (lf 8117288054694580748428)) (node (lf 581699) (lf 900825483691229248) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1099000915631702052) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 990900775847247880) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277830) (lf 3293511) (lf 8117477196528920117260) (lf 9740205143287027277830)) (node (lf 58827026554891) (lf 117653516156952) (lf 58827026554891) (lf 58827026554891)) (node (lf 981897982089117834) (lf 105014367084580) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 990896933730746424) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 8117540251321749930004) (lf 10035172900632860393480)) (node (lf 16443138197) (lf 837765192095219756) (lf 16443138197) (lf 16443138197)) (node (lf 64327135158341) (lf 860277698176778252) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 945866978798223434) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 12886237248) (lf 9002812839971183280166) (lf 6107144219)) (node (lf 138001260109979) (lf 7084387493895012302902) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 945860935041040404) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 972858889278226440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 963849490866470928) (lf 8117477220718175928376) (lf 1319055)) (node (lf 109964384813188) (lf 136352327729216) (lf 109964384813188) (lf 109964384813188)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 6936642381429482881036) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 9002677717688710758412) (lf 90117)) (node (lf 1564827) (lf 927820693713305616) (lf 972878681561825336) (lf 1564827)) (node (lf 47834057990151) (lf 1117002666804346952) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 105014501376038) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3260747) (lf 945832894541742092) (lf 2885804043)) (node (lf 90068884532266470469812234) (lf 13825064984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241755211) (lf 105015977697340) (lf 6241755211) (lf 6241755211)) (node (lf 8657969257) (lf 1098979471933562936) (lf 8657969257) (lf 8657969257))) (node (node (lf 1543675923) (lf 3416479) (lf 1098959680724336660) (lf 1543675923)) (node (lf 16443187365) (lf 900819985864507436) (lf 16443187365) (lf 16443187365)) (node (lf 51133264076821) (lf 860280996711710732) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775325369) (lf 990902975072010314) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361547) (lf 5637767203) (lf 9002857875967457067046) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 7379562420672666271798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1004421474092253204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 801730896981164040) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335431) (lf 3408175) (lf 6936723446222775697420) (lf 1335431)) (node (lf 12953329821) (lf 981870486713761816) (lf 8117513251714218213436) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 117653516222540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 972882534281707562) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42332338626571) (lf 3424599) (lf 6789149498030877360148) (lf 42332338626571)) (node (lf 61026049810471) (lf 85767007600668) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 122605478772744) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 990895278490615868) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 6936777502612443775012) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1116998268757737516) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1004411577950584844) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255266875) (lf 1098993770618060882) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521677) (lf 16107462768) (lf 7231970447087142141994) (lf 51129505521677)) (node (lf 139101174472891) (lf 117659958689846) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043740) (lf 860288694903832612) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050873) (lf 1098971775351734280) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 6936777489418304241676) (lf 4630683653)) (node (lf 1315106069256880132) (lf 837765192095219736) (lf 8117540277710028996676) (lf 1315106069256880132)) (node (lf 5973286921) (lf 119860592590926) (lf 5973286921) (lf 5973286921)) (node (lf 1925291) (lf 945860937054306354) (lf 1925291) (lf 1925291))) (node (node (lf 79174300680324) (lf 3514795) (lf 7453313349478921994260) (lf 79174300680324)) (node (lf 1974465) (lf 7379562406379015110684) (lf 1974465) (lf 1974465)) (node (lf 1513252360850833424) (lf 107758515421192) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16980582645) (lf 990899682979577924) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691175955) (lf 100066497314860) (lf 7231970443788607258660) (lf 3691175955)) (node (lf 35737953558553) (lf 138546787287084) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 1098955282677489676) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 1098999263142862940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 702640712344371216) (lf 846774593460338738) (lf 88521223348365)) (node (lf 1564855) (lf 8043708259921224646714) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 972882533879054372) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 972880879511109640) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 846753702739410956) (lf 4764917767)) (node (lf 12416508069) (lf 981890277923356696) (lf 9003002015344788996178) (lf 12416508069)) (node (lf 58829174300683) (lf 131955757547606) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3195253) (lf 8117450179329202356244) (lf 13892706439)) (node (lf 133603213631667) (lf 10469670940) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 120952655151112) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 972886377539240006) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 864786790463569966) (lf 8117513238520078680100) (lf 48929945329673)) (node (lf 33539064487963) (lf 864786791067549742) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398278219) (lf 846758100181942292) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 1098955282677071880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 102264245534736) (lf 7748515317645549535288) (lf 270363)) (node (lf 1663171) (lf 105558754033728) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 972892974139195400) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 6789140486433576091660) (lf 90119)) (node (lf 1826967) (lf 9664364560) (lf 7453367414664683094076) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 963880277192114248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 860285396771553322) (lf 7449944167) (lf 7449944167))) (node (node (lf 80396297311661228071944203) (lf 3211601) (lf 9002983962463372509196) (lf 80396297311661228071944203)) (node (lf 1053944579064422562) (lf 136347495596056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688525) (lf 111063492976714) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 1004410481660166204) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 3359103) (lf 7453232293481722200100) (lf 3422740499)) (node (lf 16443220117) (lf 1135007169977434156) (lf 16443220117) (lf 16443220117)) (node (lf 64327672045637) (lf 801717705861644300) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956054201) (lf 122609103339594) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 113255335444515) (lf 8117459196424061763622) (lf 14698111123)) (node (lf 68723839311931) (lf 9298023804341949300790) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 105013293416468) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 909817289648668680) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3162419) (lf 9002758782482003574796) (lf 1597579)) (node (lf 303139) (lf 95660598984728) (lf 9002983988851651575868) (lf 303139)) (node (lf 40136939708425) (lf 981902372551442508) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044872) (lf 105014769811498) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42334217707533) (lf 3211609) (lf 7748380189865518874644) (lf 42334217707533)) (node (lf 11745452199) (lf 1134992876326191132) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 122606552645640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1099000917242314812) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 10939105304) (lf 7969795170742057713700) (lf 46731190542357)) (node (lf 101717107957927) (lf 1117002666804314156) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 945860934504169484) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 990910671653404760) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 79167790186512) (lf 9002857878166480322602) (lf 51131384569869)) (node (lf 12953559197) (lf 138550679928886) (lf 12953559197) (lf 12953559197)) (node (lf 14832844956) (lf 882810541331480612) (lf 14832844956) (lf 14832844956)) (node (lf 17249018049) (lf 882806686598234120) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7231952416195958210572) (lf 13221601413)) (node (lf 1368103) (lf 900819985864507416) (lf 9003002007648207601732) (lf 1368103)) (node (lf 118760746303684) (lf 14362001492) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3309923) (lf 828743702276407316) (lf 1140973575)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 122608834625544) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 107759119622212) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 105564055535660) (lf 9002857874867945439268) (lf 5838921751)) (node (lf 1405189058732695606) (lf 1117012562409111596) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526426767385) (lf 860277698713649172) (lf 66526426767385) (lf 66526426767385)) (node (lf 14020102025499227422780) (lf 134155384815720) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506840682637) (lf 819734300642869264) (lf 9002920932959310135346) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 1135009369000935482) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 990882084351082532) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 891820483057057800) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 7969876222341210996748) (lf 11208417415)) (node (lf 1400875) (lf 109956263641112) (lf 1098999263142936668) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 136354072559706) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1004413779926663224) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3252619) (lf 7969903248337021779988) (lf 9346855575561)) (node (lf 12416606357) (lf 117658213859356) (lf 12416606357) (lf 12416606357)) (node (lf 51133264076883) (lf 14966128648) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528440393833) (lf 1004423676470984774) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054144109948558278664) (lf 12215148598) (lf 9002983975657512042532) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 7600959373956556062766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 1004410478975811604) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 801722100888010760) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 9150449830861283524624) (lf 9002893914660080746552) (lf 221199)) (node (lf 97926681115943860034904130) (lf 113262583201856) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 882796792805621798) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 118754235842568) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 7453223273088327909388) (lf 286739)) (node (lf 1318945) (lf 119856431841296) (lf 9002893916859104002108) (lf 1318945)) (node (lf 127008023060679) (lf 8043744296414825070664) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 882810541734133802) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3342673) (lf 6789140490831622602772) (lf 13624254603)) (node (lf 33538124898341) (lf 1135026961187029016) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 14966128703) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332403) (lf 909830485197799484) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3506559) (lf 6936741473815424745508) (lf 10403094675)) (node (lf 1098981675520901268) (lf 102260219002924) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1761367) (lf 860290892316508172) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 972892974609006674) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 688163) (lf 6936777505910978658346) (lf 1286173)) (node (lf 35738221912093) (lf 100061195894838) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398229021) (lf 1098959680724262932) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 828753594659684360) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3309875) (lf 7231889365801174908940) (lf 872488965)) (node (lf 1351843) (lf 109955994976280) (lf 7969885260326791331908) (lf 1351843)) (node (lf 57729259986953) (lf 16107044940) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 882810542271004722) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 7969759133148945661972) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 7583948873) (lf 122606955347976) (lf 7583948873) (lf 7583948873)) (node (lf 13724936103172250681444) (lf 909834889686761540) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 89620667007004) (lf 6936804524210208047140) (lf 10537312403)) (node (lf 135801968418967) (lf 119852807847980) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 972854491702034444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 122610042863704) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 79169937670160) (lf 8117477213021594533930) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 105565599039546) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16913244316) (lf 891802892548751396) (lf 16913244316) (lf 16913244316)) (node (lf 3187075) (lf 972878680487821320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696851353733) (lf 3277117) (lf 7969822179145682452492) (lf 882795696851353733)) (node (lf 10847144912192639614982) (lf 864793387331960856) (lf 945866979402203210) (lf 10847144912192639614982)) (node (lf 14497161414) (lf 1135026961187029076) (lf 14497161414) (lf 14497161414)) (node (lf 138554573144292) (lf 1098976173398417458) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3154239495) (lf 3309929) (lf 7453331363877431509012) (lf 3154239495)) (node (lf 11289920815357227327522) (lf 927827290380402716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020456222141603906) (lf 115461539381256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 1099000917779185732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 10939433004) (lf 8117450188125295378468) (lf 14429642887)) (node (lf 16711622839) (lf 1117024657037197356) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 1004393986301149204) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599005) (lf 765688905285599240) (lf 16980599005) (lf 16980599005))) (node (node (lf 121508719730837) (lf 79169937834000) (lf 7231970454783723536440) (lf 121508719730837)) (node (lf 12953526433) (lf 136351925076026) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 122606553202724) (lf 1925349) (lf 1925349)) (node (lf 3522827) (lf 107759119400968) (lf 3522827) (lf 3522827)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 891789699013197836) (lf 9739988966106397196292)) (node (lf 32438613270539) (lf 1117002666804314136) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410416439435) (lf 105012756471820) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 972882535221231672) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 3449251) (lf 8117513229723985657876) (lf 1140957193)) (node (lf 16443220147) (lf 138548935098396) (lf 16443220147) (lf 16443220147)) (node (lf 51132995625029) (lf 860268902083624972) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305946681) (lf 1098987173548294214) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946378259) (lf 12483584058) (lf 6789167522324991524902) (lf 1946378259)) (node (lf 103916399583387) (lf 8043744282121173909550) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 909832138022010900) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 891794094777597960) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 9150485859658302554128) (lf 891813888269008952) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 117660629778496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 909832139229970470) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 134148204068872) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 738667311682322444) (lf 1204357)) (node (lf 2214797329) (lf 819740897712504856) (lf 8117477222917199183932) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 136352864600136) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 909832139498405930) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3277139) (lf 7748371182666264117268) (lf 13624369291)) (node (lf 1351112876580225036) (lf 819740897712635932) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 61028197556295) (lf 122604941836296) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 972882535489667132) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 79169333690384) (lf 8117333094534983532580) (lf 14161207443)) (node (lf 1499191) (lf 900825483422728236) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 882782499154460684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615707) (lf 1004423677276291154) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 14362632278) (lf 7748461266753439596586) (lf 51129237069837)) (node (lf 11658630518499585654812) (lf 113261912113206) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 68725718556701) (lf 860280998322323492) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 846770192460890120) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 8117333081340843999244) (lf 1409392645)) (node (lf 1351717) (lf 131948911886360) (lf 7969939303522319876164) (lf 1351717)) (node (lf 57730333745221) (lf 981897974504915022) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355992209000575352874) (lf 1004411580500721714) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 86321394720907) (lf 3244381) (lf 9002812830075578630164) (lf 86321394720907)) (node (lf 1433745) (lf 837755298235498524) (lf 1433745) (lf 1433745)) (node (lf 5167980561) (lf 105015977410568) (lf 5167980561) (lf 5167980561)) (node (lf 139104933028083) (lf 945863680263340100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910035) (lf 89620667334684) (lf 7969822192339821985828) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 13825065004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1004423672578670604) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 120959097700444) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 1116971880478343184) (lf 9003001993354556440618) (lf 121506572230805)) (node (lf 516151) (lf 9298059835337991585850) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1004413778584485924) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 882808885621522440) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 7231970430594467725324) (lf 2617319431)) (node (lf 12282290311) (lf 1116994970222805016) (lf 8117540285406610391122) (lf 12282290311)) (node (lf 58829174317131) (lf 1135043453861691476) (lf 58829174317131) (lf 58829174317131)) (node (lf 16913350884) (lf 860290895269298232) (lf 16913350884) (lf 16913350884))) (node (node (lf 13892722831) (lf 3457393) (lf 846758100785922068) (lf 13892722831)) (node (lf 12282388627) (lf 10469605404) (lf 12282388627) (lf 12282388627)) (node (lf 102158438020456222074355730) (lf 118753631862792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 945864786217418822) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 136350381572140) (lf 7748542328248197529636) (lf 48929945346069)) (node (lf 2039993) (lf 819750795330633774) (lf 2039993) (lf 2039993)) (node (lf 136354006221000) (lf 1004400583371014164) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050845) (lf 891789696731021320) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414157133615939732) (lf 1134986279256424464) (lf 846777891995222072) (lf 8117414157133615939732)) (node (lf 614467) (lf 900825484228100160) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 860280998456541222) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 108858631045128) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205143287027277828) (lf 3342663) (lf 909804097522712588) (lf 9740205143287027277828)) (node (lf 58827831861259) (lf 622616) (lf 58827831861259) (lf 58827831861259)) (node (lf 1053955576127045770) (lf 105014501302310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 1004423675531460664) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 3187075) (lf 972858890352525332) (lf 9731956877)) (node (lf 12685090981) (lf 864786790262095916) (lf 12685090981) (lf 12685090981)) (node (lf 46734814781461) (lf 738667311078342668) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 1004418179181199434) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959644179) (lf 1135012670153392192) (lf 6936804525309719674918) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 837769591886659638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 945837291984273428) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 990873288056143880) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 981863889644388368) (lf 7969939296925250109496) (lf 1564833)) (node (lf 1026930679425286276) (lf 138551351017536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 972882534013272102) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 7748299120674179547148) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 6125057699778824273932) (lf 155653)) (node (lf 1826971) (lf 7896134284241535614992) (lf 9002983986652628320312) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 927851480038883400) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 1098983323579875366) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3293515) (lf 9002956940865608237068) (lf 5033287691)) (node (lf 129205167055019) (lf 1135020364117164056) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167996941) (lf 122608700391487) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200723048) (lf 1099000916973879352) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1812111379) (lf 3441021) (lf 6272640672762163413028) (lf 1812111379)) (node (lf 16443187349) (lf 100061195714604) (lf 16443187349) (lf 16443187349)) (node (lf 64327403610181) (lf 765688908842614796) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956283609) (lf 1004423676739420234) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 1335372) (lf 7748515307749944885286) (lf 12550643867)) (node (lf 1548349) (lf 864791189114060854) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 990896931314827284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 828752495148040200) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3440943) (lf 7453232280287582666764) (lf 1597575)) (node (lf 12953329809) (lf 10469212184) (lf 9002956967253887303740) (lf 12953329809)) (node (lf 1646665) (lf 119852807913548) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 972870984376451114) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957888523) (lf 3490135) (lf 6936723450620822208532) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 85767544471580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 90164181630984) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1004423675799896124) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 89619861962768) (lf 7231925407792333471780) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 109956263641132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 909832137485139980) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255135803) (lf 1098993765584724050) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 16644333688) (lf 7969840210036866383914) (lf 33537050976269)) (node (lf 12685107357) (lf 119858981978166) (lf 12685107357) (lf 12685107357)) (node (lf 12839492372788570325020) (lf 1004403882979688484) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 17249050865) (lf 846774590507466760) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8117369110137863028748) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 864786790262095896) (lf 972885278631592004) (lf 10773348923200854310916)) (node (lf 7047028745) (lf 131955220676686) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 1004418177570586674) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3162467) (lf 7748461254658811691028) (lf 85771571798154)) (node (lf 1974417) (lf 864776895462899740) (lf 1974417) (lf 1974417)) (node (lf 12396716463577138528272) (lf 122608700391432) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712114405) (lf 990899676537126980) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 100060054863916) (lf 7969840206738331500580) (lf 5838659603)) (node (lf 66524816023607) (lf 14362001452) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 1098983321835044876) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020102025499227619420) (lf 1099000919389798492) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 103914654638229) (lf 8043483056850111528976) (lf 9002857882564526833714) (lf 103914654638229)) (node (lf 1564847) (lf 113262180548666) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 972867685841567780) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 990895278289027080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 9002857861673805905932) (lf 4765048839)) (node (lf 1515687) (lf 12885426200) (lf 1098993765584797778) (lf 1515687)) (node (lf 58829979607051) (lf 136353804124246) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449960527) (lf 891817741928415288) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 3277173) (lf 882786897804951572) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1080949679992766492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089988771729391762) (lf 122610311200776) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1004421477447696454) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 11678277678) (lf 9002956954059747770404) (lf 48932092846101)) (node (lf 32439015923739) (lf 864786791604420654) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978123) (lf 1004406080929234964) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980353213) (lf 738671705165299720) (lf 16980353213) (lf 16980353213))) (node (node (lf 270351) (lf 7379562399781945344016) (lf 7969876246530466807864) (lf 270351)) (node (lf 1728707) (lf 12885524544) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 860290894061338662) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 990907372917112840) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 6936714439023520940044) (lf 155655)) (node (lf 1564815) (lf 1134986279256752144) (lf 7969876248729490063420) (lf 1564815)) (node (lf 118211393167559) (lf 13422461000) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 860288695306485802) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3244369) (lf 990868890815528972) (lf 9597722763)) (node (lf 1053937981793255562) (lf 138546787287064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755205) (lf 122609640030271) (lf 6241755205) (lf 6241755205)) (node (lf 7852679251) (lf 891817742196850748) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3383707) (lf 7969741127546529169444) (lf 3422773267)) (node (lf 16443023509) (lf 864793387331960876) (lf 16443023509) (lf 16443023509)) (node (lf 51132995510293) (lf 1004400582834143244) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284696) (lf 1098989367538212938) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 13825761358) (lf 7969903258232626429990) (lf 12550627467)) (node (lf 33539064438813) (lf 7896107283534492270646) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 81370840555540) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 972867685371379720) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3195187) (lf 6567806579146423091212) (lf 1335443)) (node (lf 319523) (lf 100059182366744) (lf 990895279094595644) (lf 319523)) (node (lf 7047028807) (lf 14362001484) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860028488) (lf 1098983323848310826) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 24740957888517) (lf 3227993) (lf 9002758786880050085908) (lf 24740957888517)) (node (lf 11745452175) (lf 95667980976156) (lf 11745452175) (lf 11745452175)) (node (lf 5302231113) (lf 105014500835336) (lf 5302231113) (lf 5302231113)) (node (lf 66528306159701) (lf 891820491177246788) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182728842672787832836) (lf 4496654360) (lf 8117369123332002562084) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 113254932774956) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 945832893937762316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 1004423677678944344) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 819734300642705424) (lf 9002893906963499352106) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 7379562422871689527354) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944732) (lf 882795693293994020) (lf 138553297944732) (lf 138553297944732)) (node (lf 17248952513) (lf 891813885987192840) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 7305739392490930634764) (lf 11074183301)) (node (lf 30239724199943) (lf 100060658843672) (lf 1098986069003403332) (lf 30239724199943)) (node (lf 118760746303684) (lf 1117010363385823316) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3342691) (lf 9002839851673342902292) (lf 3154255887)) (node (lf 63225878470707) (lf 9298023790048298139676) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 111063492804616) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 122608700686404) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 105557613084716) (lf 7453367401470543560740) (lf 12282159251)) (node (lf 1405189058262908952) (lf 16107044908) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12691900403601495457864) (lf 738671709124853780) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 14020088513050675216444) (lf 666609712007053320) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121508719763613) (lf 837748699420786704) (lf 9002983983354093436978) (lf 121508719763613)) (node (lf 11806492703664705601568) (lf 117660227125306) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876579) (lf 1004423674189283364) (lf 876579) (lf 876579)) (node (lf 3293449) (lf 945863679390810120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 8117450174931155845132) (lf 13355901063)) (node (lf 32438747504683) (lf 109956800512024) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 138553095848026) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 945860937456959544) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 3375481) (lf 909808495569223700) (lf 1140973581)) (node (lf 16443187379) (lf 119857237147676) (lf 16443187379) (lf 16443187379)) (node (lf 48933972369477) (lf 134153237331976) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926621122665) (lf 108864469794886) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107210772) (lf 1135007172595253302) (lf 990882084955062308) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 109962840309806) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 891817739512496148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 828743699054886920) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 900799095412162576) (lf 7748524324844804292664) (lf 778267)) (node (lf 97926090784102505085681668) (lf 12885590080) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162395) (lf 1098997064119549960) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 7748371178268217606156) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 131951059927056) (lf 891816087292264508) (lf 2214830105)) (node (lf 118210990497927) (lf 117661166649416) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3162451) (lf 6936714443421567451156) (lf 11476787339)) (node (lf 24741897609229) (lf 16107044888) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 12818645087) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 945860937725395004) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3539327) (lf 7231889378995314442276) (lf 12013707411)) (node (lf 1098979476094877844) (lf 12482723884) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 48934106587207) (lf 846753702135431180) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315055288) (lf 1004421478253002834) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 1335380) (lf 9002812842170206535722) (lf 15944730714125)) (node (lf 68723839311917) (lf 12214435894) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 846767993437601800) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 7453250294686092181516) (lf 1409359877)) (node (lf 1368227) (lf 5100634136) (lf 891820485338775620) (lf 1368227)) (node (lf 5973286981) (lf 16643981388) (lf 5973286981) (lf 5973286981)) (node (lf 8255266891) (lf 882803389875388466) (lf 8255266891) (lf 8255266891))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 9002776801278559600660) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302198289) (lf 105015306240008) (lf 5302198289) (lf 5302198289)) (node (lf 13724918087124272316500) (lf 909834883244310596) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312389) (lf 837759151358033948) (lf 7231952429390097743908) (lf 10537312389)) (node (lf 135801968320663) (lf 622636) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1004421473555382284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1098997069152944216) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 927820693310210064) (lf 8117513241818613563434) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 9150449853951027707962) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1004411579561197604) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 990893079265738760) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8117396131735627300876) (lf 1105927)) (node (lf 12282355879) (lf 102260219002904) (lf 9002983996548232970314) (lf 12282355879)) (node (lf 14497161412) (lf 16107044948) (lf 14497161412) (lf 14497161412)) (node (lf 138554573144292) (lf 1098983324385181746) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 5301985295) (lf 3342697) (lf 7748479269057321205780) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 85767544733724) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102157552558725185994768402) (lf 115455096930312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130803) (lf 909835989198389318) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 117658683621420) (lf 882795693897973796) (lf 14429905047)) (node (lf 16711622839) (lf 1135043453861691436) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221000) (lf 860280997248581652) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980598973) (lf 828739301008310280) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730829) (lf 79170474704912) (lf 7305757431078695960632) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 138550948364346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 1098983323445657636) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1098986069003108360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 9002902897670079692812) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 1135017065582231576) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461643) (lf 122605479125012) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 972878680957845560) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731789) (lf 3473785) (lf 945837292588253204) (lf 2214731789)) (node (lf 12013838485) (lf 9150666010240467468316) (lf 12013838485) (lf 12013838485)) (node (lf 64327672045651) (lf 666609717040283660) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024313) (lf 1098987168514957382) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1946378251) (lf 1135009371618508858) (lf 6936741474914936373286) (lf 1946378251)) (node (lf 138001394393259) (lf 131953073193006) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 909808494965243924) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 909808493555515400) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 927820693310636048) (lf 9002902921859335503928) (lf 1319067)) (node (lf 125907571875973) (lf 119859653066816) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1004413778718703654) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 6051198665889813790732) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 9002749775282748817420) (lf 1335429)) (node (lf 4362346521) (lf 864776894657298456) (lf 909830485801779260) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 138551887888456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 909820589593149482) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3293523) (lf 7969732111551181389844) (lf 13624500363)) (node (lf 1351112876580175884) (lf 837755296490553372) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 131405532717255) (lf 81368088477704) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 972880879981101116) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 765702103586127908) (lf 12013756563)) (node (lf 31339772796967) (lf 105558217064492) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1004410478438940684) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 115461539561554) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888187405) (lf 14362894422) (lf 7969822195638356869162) (lf 18143888187405)) (node (lf 11658900736126696767532) (lf 12214501430) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68725718491165) (lf 1004396186398179364) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 909820588183601160) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 765688909446594572) (lf 2483134469)) (node (lf 1315075282931302404) (lf 136347495268376) (lf 8117513256112264724548) (lf 1315075282931302404)) (node (lf 48933166948361) (lf 13825114190) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 909832140035276850) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720901) (lf 3277149) (lf 6936804515414115024916) (lf 86321394720901)) (node (lf 1974447) (lf 102265050841116) (lf 1974447) (lf 1974447)) (node (lf 7583932433) (lf 103360468844552) (lf 7583932433) (lf 7583932433)) (node (lf 16712114419) (lf 1004418178778546244) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 10940022812) (lf 8117396144929766834212) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 119852807913516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 105012756545548) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727732084829) (lf 120953259155548) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386186381) (lf 702640709660016656) (lf 1098971775352242218) (lf 103914386186381)) (node (lf 516143) (lf 12482871354) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 945860936114782244) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 891816085010481160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 7453331359479384997900) (lf 4764803079)) (node (lf 15503646887) (lf 1135009369000722456) (lf 972892975212986450) (lf 15503646887)) (node (lf 58829040082955) (lf 119861129461846) (lf 58829040082955) (lf 58829040082955)) (node (lf 16913400036) (lf 1004406083345154104) (lf 16913400036) (lf 16913400036))) (node (node (lf 11745222795) (lf 3482023) (lf 9002857866071852417044) (lf 11745222795)) (node (lf 16308953267) (lf 927827290783072284) (lf 16308953267) (lf 16308953267)) (node (lf 133605361377491) (lf 122610042732552) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 945864779774967878) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 136347495456812) (lf 8117477209723059650596) (lf 31337759301641)) (node (lf 16711688377) (lf 100067235512366) (lf 16711688377) (lf 16711688377)) (node (lf 136354006221000) (lf 860288693830090772) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050813) (lf 972854491231649800) (lf 17249050813) (lf 17249050813))) (node (node (lf 8117414157133615939724) (lf 7084369458605781860368) (lf 9002857885863061717048) (lf 8117414157133615939724)) (node (lf 680003) (lf 109964048269376) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 860285396503117862) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 1098987168514752520) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3162443) (lf 9002920912068589207564) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 136347495530520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173196812426) (lf 105014769737770) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8855513644349823500462) (lf 105015709335608) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 3219847) (lf 9002983966861419020308) (lf 10805715085)) (node (lf 12685090965) (lf 900815587817930796) (lf 12685090965) (lf 12685090965)) (node (lf 64327135158293) (lf 1004392886252634124) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 972888583004946506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 927851485340483656) (lf 7969822193439333613606) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 102266795671606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 1004418175557320724) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 81370839941128) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 9664299024) (lf 8117513249515194957880) (lf 1826977)) (node (lf 125357547602052) (lf 109956800544840) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007269) (lf 1004421475300212774) (lf 2007269) (lf 2007269)) (node (lf 3522847) (lf 7969660049559096819724) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 6272631652368769122316) (lf 286725)) (node (lf 1237135) (lf 8043708236831480463376) (lf 990893080071340088) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 7896134315027861192776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1098969576328912934) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885902347) (lf 3342667) (lf 8117540246923703418892) (lf 2885902347)) (node (lf 129204361715851) (lf 119852807913496) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132458688581) (lf 107764958093380) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 882810542942093372) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 3506557) (lf 6789149506826970382372) (lf 3422724115)) (node (lf 12684927125) (lf 12214255660) (lf 12684927125) (lf 12684927125)) (node (lf 48933972254741) (lf 1004396184787566604) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283577) (lf 111063493050442) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 131952334995532) (lf 7969876236634862157862) (lf 14698127515)) (node (lf 35738222026797) (lf 864791189650931766) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 846766893925957640) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3457327) (lf 7969741114352389636108) (lf 1204363)) (node (lf 105563922071696) (lf 1080949679992307736) (lf 8117540273311982485564) (lf 105563922071696)) (node (lf 4899528773) (lf 688204) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 990896932791222314) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957921293) (lf 3539287) (lf 7231871355800711905300) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 10469343260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 105014366601224) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 105015977771068) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074131) (lf 10939924496) (lf 7305712384087305895972) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 109956800512044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 909804096918732812) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599027) (lf 1099000918718709842) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 16912769148) (lf 8117414162626811232298) (lf 51129237020685)) (node (lf 16980091067) (lf 131953610063926) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766813) (lf 860290893927120932) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 1098976173398310920) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3309881) (lf 9002812825677532119052) (lf 10000375941)) (node (lf 1351813) (lf 1116988373152940056) (lf 9002983993249698086980) (lf 1351813)) (node (lf 57730333745161) (lf 136353267253326) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 972882534818578482) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3195235) (lf 7969822183543728963604) (lf 85771370446980)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 1513271052682723344) (lf 108864469516296) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16980549861) (lf 1004423676336767044) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175943) (lf 102265520603180) (lf 8117414159328276348964) (lf 3691175943)) (node (lf 66524279136281) (lf 1117010363385823276) (lf 66524279136281) (lf 66524279136281)) (node (lf 48933972287513) (lf 1098955282677751820) (lf 48933972287513) (lf 48933972287513)) (node (lf 14020102025499227619388) (lf 134153237332072) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506840682645) (lf 85771570872336) (lf 9002893911361545863218) (lf 121506840682645)) (node (lf 1581121) (lf 12482936890) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1004421475165995044) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 103361072824328) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 7305793435686459179020) (lf 11208351879)) (node (lf 1515685) (lf 1116998268757737496) (lf 990910672257384536) (lf 1515685)) (node (lf 99740291233317385855918146) (lf 138552827412566) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 1004411580903374904) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 9002893894868871446548) (lf 7600842263877932630150)) (node (lf 12685090995) (lf 1116978477548601372) (lf 12685090995) (lf 12685090995)) (node (lf 1089990970752647314) (lf 12818645000) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 990900782491205702) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338296188937) (lf 837769590745808950) (lf 8117540260117842952228) (lf 31338296188937)) (node (lf 67623924949035) (lf 9150449847353957941294) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398212635) (lf 882810540257738772) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 747678904554258440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778273) (lf 864770298393133072) (lf 8117450199120411656248) (lf 778273)) (node (lf 1613893) (lf 1116998268757835840) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1004406082137194534) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1098993765584617480) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3260711) (lf 7231862344203410636812) (lf 548871)) (node (lf 1826959) (lf 8043744265628499492880) (lf 8117450201319434911804) (lf 1826959)) (node (lf 127007486189767) (lf 1080973869248577608) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 1004403883382341674) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3260753) (lf 9003001976861882023948) (lf 10403029131)) (node (lf 1053944578863022218) (lf 14362001432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167947789) (lf 118760074371160) (lf 5167947789) (lf 5167947789)) (node (lf 7852679219) (lf 1004411581171810364) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3408255) (lf 6567806592340562624548) (lf 5570453523)) (node (lf 846777896962130068) (lf 900822184887795756) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 64327672045589) (lf 860288693293219852) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284664) (lf 1099000918181838922) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 13826023502) (lf 8117477210822571278374) (lf 14698111115)) (node (lf 68723570860077) (lf 109963377180726) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 122605479460884) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 990882084149297160) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 6789167508031340363788) (lf 7158066364012550996100)) (node (lf 352291) (lf 102258474057752) (lf 9003002003250161090620) (lf 352291)) (node (lf 4899528713) (lf 1117010363385823308) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 860288695843356722) (lf 1925227) (lf 1925227))) (node (node (lf 42334217674757) (lf 3277145) (lf 6789167512429386874900) (lf 42334217674757)) (node (lf 16040452267) (lf 7084369465202851627036) (lf 16040452267) (lf 16040452267)) (node (lf 7583948877) (lf 122606686879752) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867093) (lf 891820484734795844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981044251920580612) (lf 1335320) (lf 801730900605157412) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 5637767212) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1004418175020449804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 118760074444888) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 864770297587499024) (lf 8117459198623085019178) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 864793388137316410) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297944732) (lf 1004410480049553444) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563659344281792) (lf 909828284765110280) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7453313345080875483148) (lf 13221666949)) (node (lf 56628540203047) (lf 100061195714584) (lf 972886378143219782) (lf 56628540203047)) (node (lf 13490503876) (lf 14630469716) (lf 13490503876) (lf 13490503876)) (node (lf 16980517099) (lf 105015306682418) (lf 16980517099) (lf 16980517099))) (node (node (lf 5301739535) (lf 3178857) (lf 7231970434992514236436) (lf 5301739535)) (node (lf 63225878437907) (lf 900805692481929244) (lf 63225878437907) (lf 63225878437907)) (node (lf 63228026216531) (lf 111057050353672) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1098986074036666436) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 10939367468) (lf 7748515306650433257508) (lf 14429642899)) (node (lf 1405189058732695576) (lf 16643981356) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12691760790363645214744) (lf 1004392886789505044) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020102025498824769596) (lf 738667307118723080) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386137229) (lf 864770297587662864) (lf 9003001997752602951730) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 119859250413626) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 105014367158308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 972885277557686280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 882782499758440460) (lf 13356032135)) (node (lf 25841543503883) (lf 963880277192015896) (lf 25841543503883) (lf 25841543503883)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 945857083193573432) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973577) (lf 3408249) (lf 9002920916466635718676) (lf 1140973577)) (node (lf 12685041829) (lf 131951865233436) (lf 12685041829) (lf 12685041829)) (node (lf 64327403610195) (lf 134148203995144) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 108858631249990) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 864793393975787578) (lf 9003001990056021557284) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 11677564974) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 891794096455729172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 846758097832804360) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 8043681215233716191248) (lf 7969885253729721565240) (lf 188431)) (node (lf 97926681079912863791333380) (lf 1116998268757901376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 891817740720455718) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 120953259130888) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 7969732107153134878732) (lf 1106053)) (node (lf 2214830097) (lf 136349106503696) (lf 9002902924058358759484) (lf 2214830097)) (node (lf 127008023109831) (lf 119860189937736) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1004410480452206634) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3195219) (lf 7231862348601457147924) (lf 13624270987)) (node (lf 33538124898317) (lf 16643981336) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 105012755791880) (lf 5302214727) (lf 5302214727)) (node (lf 16577896691) (lf 945859282216828988) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1335363) (lf 7748398213060121411620) (lf 14161191059)) (node (lf 1098981675118133396) (lf 1116994970222805036) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103367511432038939215151174) (lf 1004406080392364044) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410180837560) (lf 990907379560972370) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537051025429) (lf 1597524) (lf 6936804527508742930474) (lf 33537051025429)) (node (lf 68723839311901) (lf 1116992771199696950) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 860278799299035172) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 990883183660941320) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 7748398199865981878284) (lf 2483101701)) (node (lf 1400995) (lf 5637505048) (lf 7969903274725300846660) (lf 1400995)) (node (lf 7047028805) (lf 16912449612) (lf 7047028805) (lf 7047028805)) (node (lf 8255266859) (lf 1004410480989077554) (lf 8255266859) (lf 8255266859))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 6936777493816350752788) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 7379535384781250838556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583948817) (lf 105015708942344) (lf 7583948817) (lf 7583948817)) (node (lf 13724936101522781798484) (lf 1004413780731969604) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771907383428) (lf 864780749122306076) (lf 7305739405685070168100) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 136347495530540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 990896930777956364) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 1098997064119607384) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 79170474541072) (lf 9002983978956046925866) (lf 86322065875085)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 778331) (lf 909832139095752740) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 101162049536008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 828739304229896204) (lf 1006706695)) (node (lf 11745419399) (lf 981886979388424216) (lf 990902975675990090) (lf 11745419399)) (node (lf 1663051) (lf 16643981396) (lf 1663051) (lf 1663051)) (node (lf 16108044516) (lf 1098976173398679602) (lf 16108044516) (lf 16108044516))) (node (node (lf 9731956875) (lf 3539307) (lf 7969840197942238478356) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 963856087936237596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102158438002440724053245970) (lf 122609640030216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 119857706909740) (lf 9002893903664964468772) (lf 963870385950048390)) (node (lf 1581241) (lf 6863008546213539004462) (lf 1581241) (lf 1581241)) (node (lf 14564376776) (lf 1004396185324437524) (lf 14564376776) (lf 14564376776)) (node (lf 17249050869) (lf 846753699786227720) (lf 17249050869) (lf 17249050869))) (node (node (lf 6936696433977169445004) (lf 9664036880) (lf 7748479288848530505784) (lf 6936696433977169445004)) (node (lf 565315) (lf 9298276008120105762874) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1098968476817285156) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 972886377069330440) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143286557491204) (lf 3260743) (lf 7969903243938975268876) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 5637767192) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 105013293342740) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 1004421476508172344) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 3506553) (lf 9002956945263654748180) (lf 2214731785)) (node (lf 16443138213) (lf 819750793317302316) (lf 16443138213) (lf 16443138213)) (node (lf 51132995624981) (lf 1004384090159480844) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 1099000917913403462) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 105564055699520) (lf 9002776811174164250662) (lf 3959660571)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 945837291111350280) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 79170474967056) (lf 7969903268128231079992) (lf 1319063)) (node (lf 125357748953282) (lf 131954281152576) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852564549) (lf 945860936248999974) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 6789068428839538032652) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 6272640659568023879692) (lf 1138823)) (node (lf 4362346513) (lf 85767007469592) (lf 9002920938456868274236) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 113255335444556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 945860936517435434) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 8117306064141126238228) (lf 7453250302387237781643)) (node (lf 1433647) (lf 864776894657429532) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 105013292728328) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1004421476776607804) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 89619861700624) (lf 9002776810074652622884) (lf 14161240211)) (node (lf 31339772796951) (lf 105558753935404) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 891817738975625228) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255332411) (lf 115455701016658) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537319477269) (lf 14631067738) (lf 828755796904312874) (lf 33537319477269)) (node (lf 11658900734477227884572) (lf 1116992771199762486) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12839492372788973043788) (lf 860285396368900132) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658034753) (lf 972870983906312200) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 9002776796880513089548) (lf 4630618117)) (node (lf 1315106069726666786) (lf 138546786959384) (lf 945863680867319876) (lf 1315106069726666786)) (node (lf 57729259970569) (lf 8043744299713359953998) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056427) (lf 909824987639660594) (lf 2056427) (lf 2056427))) (node (node (lf 702640716170477700) (lf 3293533) (lf 7231952420594004721684) (lf 702640716170477700)) (node (lf 16174669969) (lf 9150422815860589019164) (lf 16174669969) (lf 16174669969)) (node (lf 7583899665) (lf 122608163454984) (lf 7583899665) (lf 7583899665)) (node (lf 16980549875) (lf 972885278027612228) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 828752498369429540) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 688172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 76972794044428) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926889558109) (lf 122610311299164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121506572230797) (lf 7084252365015470014480) (lf 7969822200036403380274) (lf 121506572230797)) (node (lf 1581247) (lf 1135009369000869946) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 945846088077295652) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 909830483788398600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 7969840193544191967244) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 900825483422728216) (lf 9002984000946279481426) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 8855419057754612645974) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 882810542673657912) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3539313) (lf 7748515297854340235284) (lf 13892706443)) (node (lf 12550824083) (lf 113260167282716) (lf 12550824083) (lf 12550824083)) (node (lf 133605361344659) (lf 120952453586952) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 136352529055788) (lf 909817291662245924) (lf 18143619751945)) (node (lf 1531963) (lf 7084387489496965791790) (lf 1531963) (lf 1531963)) (node (lf 16644776136) (lf 1004403881905946644) (lf 16644776136) (lf 16644776136)) (node (lf 16980549853) (lf 990868890009567240) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117414155484147122316) (lf 819734302656217104) (lf 7305793459875714990136) (lf 8117414155484147122316)) (node (lf 1614019) (lf 9150485886046581620800) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3227925) (lf 945866977925742600) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2885787659) (lf 3195211) (lf 7969939272735994298380) (lf 2885787659)) (node (lf 90068884532267570048622626) (lf 138546787221528) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 105015306608690) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 122607895380024) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170764) (lf 3375485) (lf 990873288862040084) (lf 87970662170764)) (node (lf 16443220153) (lf 837769590141796396) (lf 16443220153) (lf 16443220153)) (node (lf 51133264076869) (lf 860278797688422412) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554777) (lf 972888576562495562) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85232590957988797898440714) (lf 13423108168) (lf 8117414160427787976742) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 9150422830154240180278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 972882532805312532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1098959680723648520) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 1116971880478769168) (lf 9002956965054864048184) (lf 1269911)) (node (lf 1630279) (lf 963880277192048712) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 990896932522786854) (lf 1876165) (lf 1876165)) (node (lf 3178789) (lf 8117234002149041668108) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c95c535d80de1874211535b84721cb439382e4a6b3038406e802e87e30f5c1f85185a30a13bc284850521bd46168c284fd09f243828c2d0f10a2248ea855c72b0b4e1d9a272c3e509c9429e85390ab0a224612853c4fd09f2429a9abc219071205dc0d7535589fa48f29a9c51109fa48fa3fac8630fe94d460be8725099a15b29a7c72d06f94d362a4853b151d499e92290fb0a1a499a9a5c66d0cd617b2478c8f311e14d269a4934b035206ac7a6534b9ef606947af53499ede3d5c0d38fc4a68f0aac1455345a1ce491c2789240a623440492584fb24c52afe1eb8043025e4c441f844e58d4e1392554cb4b15962afc1c38aa8a32316fc37084130a654626856919109f64622272c12109c94d0e2cc8c34a683299c52d838714794cfe1f1864d0bd92d2e5a58b2307122c5a1bfc3c106fd4cf602883fca677045c27353398b7e15625f7c5bd0b7e138230bc61b0c2e1e5a16ac23105a92d2e1c6839317692b9e5738bc907122fba5a3cb47099a2d2a99bc3e5022e139299ac72d06fd4cce9998fe509e23fa2999c50309ee3f8a96dc7a525b54cc63d383d4a65f0f94272532d8c1e0174314932b80ee4ca646987cd91821f32940c7910f1e4a021c0c3c107014c9e1e0872d07014c96326809d051d4c8e2f9862884fb08bc03f827c8ceb19e433a85ec87db0f5c1f65321845e01fc1414acf93da2b3c0538b24a4674c84922843324654c8621f842b249d4c7e2a58c14a63b150c2a08c1aa6374c6c0b481631fed4c6e82981611ff94c6621f85f307e148e6248848f090a48e298bcf99215e058c8ce5315845e0224141486d918221b2989c109008213f496392c1025d1f8e46087e2a62321bc3f2c8550fc93f467f28ff109f23f42987d30f0a1e13dc7f3530f9fca13f47f8530d8f360f2a985c82b0fb94c2697887a30f2d4c1e1f085c10b7e108a415c8fb10554c1606d80fea60717b435d8652a6030484274432587760c9297fc7c110cd4bf601c83eea5f70f8403480e508454be60498478a5ef061c0c18478a5eb16fc32e802f03020842410c90d10414bce0fd820d01fd4bc639487270bd90326322867c818b031400c80c8a5df024c23d44a98b82039425452ed812611f2975c6410cad4ba602392ab005d4b9e392817d06d14b861e0873525b719ac3cb41e18b7a0f0439b879683bf077c0fa81e0a5ab14440838130848717d412152058c26019420551bfa4f621c603a87c790021f0647e87c68baf480c12482690bfe175a3d9c1930ac21cec2d845d79f66092489d822b25aa17bc1218fb323ca10fc2fe92d50bae47dc1ed92050bde201c3e0886d07de0fc424484870a221ecc8299201218e01bc02381d1237e04da3d9cfb3049244ec96a85ef25b21ecc43852d984561ffc12148719f6647bc02e91e5087e4b542eb91f707b621c424b92988e2f1cb43cb47138e2e1df438952d5807200dc97091e48baf175c1eb92d48baf175c96ac5ff23c94b3e0e880c68baf4b3c7d985fd240a10fc2eb886d0f82201c30085ef22764b4611582428baf17bc2eb85d307e2142c27c92d908f94b3e7d985fd240a17bc013809320a600cc2ff91e507ae10fc96a92cf07e24b6c9689200a5ab3ecc0499053006602748ce92d50bde21b43e088070c0249ec89d52e581e602da96dc493090e4b6a968c5d70baa13e496852e38eca0eca8dfc101100e1f0443687ff0f6622541eb85fd240a17bc08a8117237e47ec34784f909ae0fc428992e2848b08ac1498244a5c7175c2e88425085210848f752e18c0e44ea96fc86d0f824b76403927aa5b747dc0499052a5b348042b891fa8f7b1ef447286b6a5af1b940aa833aa5ab0a54300913aa5a71ffc93d52d1a3f615c4273487d90fa23ec4324241807e08bc14a85fb04814b3e1eb92cb218e009c00c83eb07de142c01f920120a64b360e88136a59717dc021851107e54b2627e810902614b1e2fc8244a58b1b940aa8530a58704c4960c8050fc323643f052bf82821b3c0b786fd257b1fa446188f68057190c2f6802b051d4aee1dd813f0da20c9c37e8837121a23b295cc72b0b054ade04880bea56b0f8c326809d08f51ede2f887c70f9a1edc3e088e311a64ace35a85c90c514ac618482ef21754abe39a837ca553001c00292a8a55b0244155828ca557044c0888210a53f20ac47d88e0a53b184494f862910174a7440544a98cf612a21fcc3df07f14aa634782d4a54f17042544879918221e2952c8fb10f94a8e1ef83fca5431ecc438529f800e00043088250a527001c0029292a53b23ec467529187be4a42409c8fb10254a6e439887e91371ef444d40098012000494cc60f08114a5e1309022a52b18a4468c7b711a14a4e1b0868f05ad20c63de883090e71edc43943fb87be0fea406c8fd10194a4630183fc910b1f04442528f91f6202a946c82f102b23ac40a528b8c2218a232ec14f02a600ba32cc65d0ba61962944c151029a00ba943c72b030e160a1e6c3b707994a160fb81ff03b94a0e0c1818708f94a060dd81c70421009611a80250bbe097a93fc1f90402077293ec50b09e647fa93dc22b04810b8e11a85dd05c6097a93cc7830ef606141bf52778966308293ac4bb095a2822939c4b9095e3022938c04b07f949be27684ff21e549b6936926f006600dc7fa526fa4da3d9401e8f4ca4db00d401d80411e9d) (ReplayFast.packedGroup 6 0xaf450b8bf92576311c2588c34a5772ddc066821f169e19bc3278c3501564f949f18bd30e5a061499393df25760a329f1c26d070e4f8a9f2c38507522f4c13693e38536206440e882110ba0a9c3b583cca7c3285c63784bd18694f7e10082ad070120f60a586d303e620f419253dd80b6094a9edc14d066d4f660aa8532a7af20fc3bc53d5830a076a9e9c77b0efe4f462c293cf84024a9a958c05b0c224ac23fac7f50e914f361008584a79723443fe53c9816e4f1e3ec886e902f1efc40b53c58c524f0e4688866a783088498253bfa4fe03fa9dec0db0cde103425553bb80964d8a9d1c3c127454ee620684a4a76f1f9c42d83cea76b0b1432c53b3882212aa9d8c40d08954ebe1e681b10fe6217a9d6c51125eb4e141f846a18d421b9a09ec0bd25e904ee09e813b05aa20c43dd53ab8302060c01753a98d364cda9d3c185264d4e9636e8796a7471cc41bf93a18d421e5a334c669054d4e7e314939d91a220029cdc73507014e660bb838903614df61cb937ca72f05dc38e836aa72b190c14553938f360f349c8c74b271f235c42c538d84da0daa9c5c8c71146146a9c4c04b07f14e1e9689385901221ba9c1c5b30b09030602380c08feb1fd4484472582fa1c941b55381881e17b29bfc5ff07ed4df63cd83cca6f7061c2c253798c3a10829a8c20101fd4d1e0c887370b094d1609581aea65b086498cc7a107994c4e1e6829d103a2172986c093018d4c0e3958584a5fb1da41e648df90c2237a96dc7e910bd4b5644d886aa58f235c3a552bf812a4aee04e92a6a5631efc3fb52ad83e6232294cc66f095546fe2fb936c922b103429949138bee4b62488c5fd2605243e219932c921b00dc8df490b8a864afa481d185268924061a392ba805708dc01548fd8b6e4d4247dc03926311ca639492da91e708d49a343fd87c60ff2475c3b726192396115931291bb0f5c97e48db87b24a62461c041258d09162fc8244848708ac12148c180864b5245bc3072561218e11b92ac85a308c4168423d845608f21e7c3b7079d0a9e1de82a684ff08bc13f4283845e0a0a140c22f050111be1ed846e880b0f64202440b87b2102a193c3bb064d094e116825284a308b412842a9877a0aa2235c3db08d50ca61dd8328854b0ef4152423f845608fa16bc23105ad0b4e11882d287970edc1e543c9876e0f221f7c3d707dd0fae1eb83ea87e70f5c1f944d787ba135a203c3d9080d10261ec840889a70f7426944db87ba136a26ac3dd09a915be2db856e8fa7218c3e9408b90c6022a430c86310c121464318850907f218c41f481f90c6207a3f5c8630fd507ce46181f28fe7230c3f94855918622da3edc8c30fb51fa646187e8802b215400a480990aa20223ecc8550fb11f3e42a87ce906b215441a47bf91821efa45fc8c1117d22c646088b09123230444847d791821f5a44ec8c111391f0e46e87c291b3237446d482791ba209a40ec8dd1039228e47988a291af240c48048b3920622ca425c9031095206e481881a918b243446247d1921a1f42424c90d109120de4868836919b236447248bd91b222f2457c8d9115d214e46c8852908b236442248bb91d622ea446c8eb1119220647588808fab23ac3ea48ab91fa22aa445c8fd1115210e47e88428ff723ec3fd417f91f605fa3d8c8fb0f61225647d88948ef324543bc48cb921e1de2464c9130ef1231e4888778918b242c3bc463b91ae18ea2e7c8c90b9d1ff646385ce8ff723142e747f9919a173a3fbc8cb0b9d07ce3fd81f28fdb1fe40f947d38ffa07ca3e8c7f703e505fe3f6817e81171f4c04547c38fa2022a00ac7c300291efe3df80148f771eec00a47b98f7200523dac7b500291ec63d88014a6ef013c951436987720da21b5c3b906d515b62db856c8a2f16e428b45198b72146228dc5b90a3549de25c927688d30f6c234446d87b611b2233c3db08cd13661ee84d8a4df141c93742ad846e0ab29b1c3df26c54d7e2de935ea69f0f049a752b98b7a4ae2998c3bf266149c61ef9270a67b0f7c99e533f846e4cfa99ac3c126694cee1f2933aa62b18e498a52f787c64bda97cc3e325f14c063539300a5db0f8c97652cb87ae4b2a973c3b925cd4bbe1f192eea40b0f6490252af87824aba943c5a7250d0ade1e282b6851308dc144428d846e0a32145c23705154dd61f192708aff16f42bf43f787be0fda23fc3e308fd11e61f1847888ef0f8c23b44a78b82129a252c5c1094912ae2e084aa86730f0c19c433d87860cf219fc3c3067d13861f284e087070f041c1437d87820df21bdc3c106f5097e11a825e851f08dc14744e987ca13a2271c3e509c510861f084208a6b16fc29a45338b7e14ca298c5bf0a610cde1e1833686770f0c19d42e584720b92148c2370521108e1f08422883f0f8420f441b87c2106a20ec3e1083911ee1f1847a88fb0f8c23e44e787ca139a296c5bf0a5914be2df852e87ab0efc1ea45878b7a161a2c1c5bd0b0516062de85808b0b16f42c2528387c64a0a9aec3e126b92fbe1f28beea64b08dc99252c58b7e4b1296bc3c325ad4dce0279290a6170b5498581308fcf23cc3f3537180860fc29b7c83d114b230c452483991e620e29b6c6b526d70fc49b4c86d11cd46260838abea14f429c8c442ad855a025414653678fc6239a9b2c61b0e1d4d8e2ff83fca6c3193c32885eca6bf)) (q (ReplayFast.packedGroup 6 0x376a6f0d4430ab12c7e6f08161195909d6a2d89630ffe20ac40288cd148e365c02088070fc604c40978b1f288e09d47025447828e0864a2386b70d6a0e5c3cd83491bca0f2c6f0885b05ce20e46ee940305a909d613a8dff0bfa1d7ca288caca8bb10dc7015451948e365c020945b12c6201c3f1812f02621ffc415814702c2058c6f08dfb05fe0bb43848de51bba1b241c4868b05ad51365238d9707820efc59194531bca376c14a8cff28931d945dac1d5076509d65238d97008209d470285f925a209d47029447148e365c2fc945b0082201c40287e3119a2ed213ad45b148e365c0208cad12c6201c3f18131025e06a40b0827492c7291c6cb804112c62c7e5238d970bea380a4b1ca4725a2365a13acde505fe37820a3c9631bca051c70282ff28c5051e58f8dff148e365c70185f5028e09d4020927b100a233440387e328b6511c2878bb582621adc39d945c963f2ed458f93bb1bd12c7ea248e05028e09d42888b1ea893258c6f28bb5285f07541e083bf18f71d8c1d94bb5976a37a42ff8cff148e365c70185f5028e09d4020927b100e1f34a2d822b14ce376c1fb807f195a51240b18dfb089237bc1ec805d0f7d2ed667f89631bca291c6cb8e030bea051c13a804124f6201c3f1945b07820efc5da8493091237fc6f987650c820ecc32d81930bfa04c42888e04976b291c6cb8e030bea051c13a804124f6201c3eb89631bca514c6ed83c1077e21b4965944d1c0a064c3b083b296cf064ca284963828e09d409281fb04060efc1c2896319fe075c0d28a9e94cf0f041e2864326c60064148496392c637740a38a6692c7291c4b18e0505da09a2522c60324e1258e1c28a471b2e380c2fa814704ea010493d8805119a201c3f1812507820efc3559447062e51646fb92c909fa1adc1c88b0c84eb3544a3182fd05d63794a178ddc84e7201446686b282bf0f0c1e283bf16b20d1c52241479c060f043c18791078a0efc59194531bca376c0a38d5105fa0c2c6f08e050e1e1bc45da826d16cd051ea2d8a471b2e0104a298ddb1646379470185f5045631ec1da83c5077e32b496887ff1056518c17f82e71c0a3774a2382d705aa0d941b3827304da09d44b1835b0ff61ec45228b670c16183402b814702be1bb49565463948e09a2a2ec19307820efc0d4945ca8c31d846f281a90ebe37faa2fc69b0d9151761d98de4a88f1a3ca238ddca8b704240838df71bba51661e083c328af048435382e4a8ab190432954518e760ecaa23c3c107861a2c34682e5024237da58fc3bf163d4a36001800505064a3416b542f96460f041df8b0d28a650ba591ca471b2e0a4ca2a4a6787820efc5868aab285d291e5338aab1bb6099c6f083c10f060f0c3c883bf1c06291c6a8830d05ea0c1c702870f1bba3794378836116fe2ed41a19340948f299c5558ddb04ce37841e083c3077e2c8c52382f7061237746f28361195a05845248a2f068a0e549a086c314b9291e7018a671556376c1338de107821e0c3c883c51c0a1c3c3788cad02c2291c51e826d14b52c8e5338aab1bb6099c6f083c1078a0efc656816114a629141368a3095570f041e2944694cf099c6f087830f220efc5558307061235447028b231c061c3c3788cad02c2299a591ce0319fe2aac1838d5100760c2470282ef1bba099c6f085f10de2514428485111bf637a4028860707f611246568def02c2243a555ccff04ce37841e081fb04060f0c1df8de528ae2c8c1868d5103ae069454d8a9d153e0d141c58aa90d862aaa591cde51c0a33fca2b82671bc21e0c3c88e030e1e1bc45918a3ca8af0a5ca2a4b2387860efc584cb2306862c22a2acddb28a70f041e29394a8a31a3c083945105aa20cc41587e311c204bc1a486b4a8a30d141a1944f825e4d9c35a544d80fe02e2401c7d510054dbea1892d0864f4dbc193544b8e761962a24c42501e601eaa23c0910511511609792c10485510e289851d1bde5106219860f00ba102aa1fc041287b04bca1dd2c125a150e6214860f264550de1e283bf058d50d628e9336a8671e0c3c8870ea8631ad44668804a85f0d846ed542d8d1e1ad2a15c69b2675502e2a1940aa85320dc42b54279832302425b89f0a7431a949d05425808208f2a11c7b10fba04baa10c1ff0b0d507e95384ab08e24e02a0ec43b2645506e01b85f9283301dca0bc7c725a1505602d803900ee4bfc1f654138a360ffc227541183221cdc2c140d781ae0364017540f82ee1c741b443278da6052c193540d873209b49cb540b82821b3c28c540985921aac18b5407a51200bc16d833aa5d3024411b92e8a80b16542c78c58a8070d1c09f86d1064d50062a1854918954c7e98e8a9714e214fc547531da63a4c7c63253ff969e2ca42a58a38a7fb06a40d58ffc823f055429a411b823e046c10853fb942e12c462353f98782061410853b381c619bc9d953f7830a0e029fac255056d4f861a18a96a5774f8495d8c47095e30d295dd2bb18dd4fce6378a17096e311a9f8c67b01ca12aa9f7c1c525554fb61b583cd27d7212c42c53e9812220729f3c223075e0d5c99853e5a78a0fba9f0d2bb27c2088498280a101760aec160881d274e2fe46378b4f16ee20645e9481d8c860a3240cc663070e09b414d8819103a208442e82a703ca4c629efc4b918354aee16292baa74f0ea49d352bb8586) (q (ReplayFast.packedGroup 6 0x1ffc950808b08094af61e083c30ccb0454172440599da116c2468ce08117017403a84b70811009695e816c8013365c1e183bf1b56373c6d8842901160024012887b25421f3c43286651a9610146ea83051b46329c01c943928fe0d1c1a48b88880b365c2028db0804b36ac0458dcf1b2e36c421480251a96010c332886f0f9e522a202c4052911522e6a58d971b62329ca3f8161291309946d140259b56022c6e780091b2e36c40128dc92912368c22d84051ba952266cb8db11b56373c214860f060a329c6ea805d0816144ca448dc308a214143778c10a913113c2ad40259b2e36c42149485004a375428583f110d623342028da305d60bf46cf8da70d1e521e3a186b6880b1bc4a1c4025a90a365c6d884290c1e009443787cf194e017446d40099b2e36c46e78429119e234c950886d0cca352c2028dc9004a375428583f107d600fc004848719f212546db94678c824bba012cd971b620f0c1e28025046a17f4a4283f107de13cc24384931b7a36dc67c869b022e190404980470bda00bc02a9466a90b00e465344059b2e36c46e7842911a621b43328d4b119e10146ea845b8bfa520a202cd971b6210a430783d7080a23ec6534405a5420f5c27c8dbd28b2045c6cf82310d1e1fec20283ef006200fc9668cf8880b365c6d883c3078a521412f85dd266e4cec2898571080a116c6db54858c5e015400f8409092a116c23d8db6a9071d7c36494818bc6196a332c04307e218ee27d85110a1a36f46ea8dc90d360d8e2fe827b8ebe1b22045c35b0115033e46686b481171ba46cb8db11b9e1e0c3c88da30e1e1af465384290c1e0f5c01c805d121e50e40b088cf11a6352c950882b0f9a21b417c830b0812102c03a83ef1b3e369c067851304624cdc6de8695021e1fec16b87b10cca09ec231872306c6028c045863aa31314448c45475808a51d4968547f80ba01daa3ecced0de232daa3dcd97198d51e60208161283151de37882651cbd51d640088d1287151ce97a92d0a8e301740b08076a8df0584653546ba8d63ab4a36c433198151ae6cb8429087e331aa34c0910521519e2ed860925de1254204546580fe02daa31c8d10c4d51863fc880924f55176437945b9012090a46dc8db00ea514625b8626a89b01d431380e90cfe0b1aa23c0370ffe090aa22c3c1078a5096326809d05214e7645288c893f717fc4fd4dff9bfe135a6fdc037048537be9ce862694f329e461649fb93f6051c6fd8dee9dc31f8c0984def99ce365c663820d0f2a12ac1e083c3078a4cf49518ca7002e0064018804b04be090c64b85db0ffe11ec14892a5199a32c424b80811a4b18e42354a7d94fa2f9e5f38b96985f006c9514a79986a150c53d49fb828e365c3ca820d07860f1425589fb2546005c00c825f0bb611ea4fdc1471b2e08343ca84ab14f2144c6fd878b0782080c1e183c5267a4a8c00b8019003600c4027804b04be4bcc2ed85dd05220b949978d250b0e37bc7708edb01e627dc26689fa94f329e46fd81471b2e08243c583c10f2a083410183c30f220f1499e92a307ee005c00c801b0062013c025825f09564bcc2ed85dd08f60a441728d25185e14d42a984e70b0a099418a830f0ec61b225f3c343068e2f9a770c0f3092e27d2617c0f313f129e60a38d9714f23cbc77084330c1e0174205887b10124cf49518dc30062090a53ccdfb0f22051c6cb82090a6629e40b18169284a308c2a4835b185d50963c187910e2a3574617937319fd37ee6fd8146a73f226c43b53878bea4e7c1214ed58bf24b424d7c543142126b64d68345135d381608394449bff22744034dfb9b2e0f043ca820d07860f14255933d2546005c00c801b0062013c025825f0bb61774148847b05ca34942428def9ae63b5470d8ccd1b6e38f41ec822f052a01fc02e81071bd25092692cd3d19e6347c6848d25192e33e468183d90462041c02e8089048637a63df88069bcb49d460484b113e1365e1e183c51aa31874037825e99ff33fc6a88f350de23cba6a8c6f70de63d1a67fce731cfa1bbc7404b2380820584a224a478c824bb20a3c1471aa2291c6f4804f2546291c2ff8de8948f33fc6ff848d148e365c02285fb19fe37fc0a38d511bf6142c702830b1bca2c8c6f74dfb948e365c02285fb1be74e1c1f94de190124b4267fca471b2e51346fd8de90bf6011493d880710da37846fd8de9028e3544247848119fe37cca21c0471c0707449864dfb828e35446fbc04f26c537be93d880710da3786a2e83ee9bbb1ba42af4ddb8e7616ca656c16900ed258e40387d7017109d63078404828f09d40a38e050a2237a42ff8962963f15c4976496384ea051c70285111bd2258c40387cd0a1237ec5238d97008249c467f8cad07ee10942248def14cf01740798074828f09d4a2d8a471b2e01043c5820314ce051c6ff850d1bd2180c4b188070fc604b40d3858f19fe4dd42c28a90828f299ca2d8a471b2e01040a389630ffe201c41587e3025a2c7c2fe946305fe0bb43848de51bba0e2416b868b28c21b2258fd45b14ce291c6cb804112c6201c3f1812d04ea1e0c3c88dfb0a0e13c46f48df7148a180c34d8cff034a379417f87630e2a1b22533ca671bf6058c6564a679c062c7c3848a471b2e0bfc6f28b23284a1ffc9508cad10560bb46ee827528b637846fb869505ae13ec1b08de914ce) (ReplayFast.packedGroup 6 0x516413c8dbd0d1a38e467c8dab09f239b495e8d4b07820f0c172801b0202009c0218f1d148e158426c889f0fca3c5a78ecdbd09f236dc78e886b09024b2a78ec0430fc23c5e0988193018d39b6a2c8dbd09f21a341eb85e328d2366c78b94a90d6e238444a84d90ac24bb46db86391cd93c5ea2c946b1a96178c6de84f90d1a0f5ca5588e1008e51a46cd878b040639b431c8db70126291c96785829cdb002411687fb0c22373a70dcbb51b9115be3088ec884f30bdc17a8e39010a516413c856f1b223c8c7a3946d09f60ba47408ced19a710dc0b08abe84f33c5c17a8e3904f2334c1338d0e99a70bbc0fd82031a26075c1a086ab07821e0c3c883bf1a7a2d2e38786f1155109e6a2986ab28b20f043c18791077e0bd417782e904f2355470f8e0d1c22010c66992c90e1e38ac3788b4a99a7042434685110fba1f8444a886b09b24b2c2b08a470902386a13cccd31aba39b402185110d1a04241eb8009045a39f465b861111f6016c432928f0f621fec13c825099a73c746b08e950a2204247538cbb19a610fc55f4f1d8d561e0c3c8870f26823c746c58ce709f604240b08439157d4d061e083bf0de24d046698d79193e1a3427c8039087e4db2669c6f1008614440b08cd30d1a10dc9b64f178d560f043c18791077e0bd417782e91ace3a1c72f8ec90e1e33043788161268138e671c85f10bee3b2271cc0850ade17cc7a385f305ee373a2b7cdab05ee3b3a042c23b011615bc78b8e3928b2362c78e94b709f6042464a804525a252d404254b7a8b23c7427d8109008a3d1c1768e7d25a252d640387e3025e058467354b38036009c06154b1803e030aa36c10128d9242e00d8027018d215602d8439028d15be71c8ec8810b4b4434684fd02120f74004822d076a1ffc4038805112a1f8c46684d709b24b2409786b50d6e150c36781410e3616540bc82150f321bf448588f700b621540f987b1010a15ba039c05b02c201ca78bce391e2e3b2213bc24f04ee1fea78bc0451e2e52be6f088e89e2f4af42ea85e30d160be4a2c8f171a56351427c94ad8d6e1cec32d4f17a57a045417c94591e2e3d1c34594ab8d6e52a639d94818baa5202a34c3c1078a51a2a53c04725993c5e02394a7008e13e428592cd1e2d529e79184f3259a3d02a2ec05b00ed38e6a2c8e39008a517417c92bd022a1a2c2f185d505d60bc412188051002233446894a7008e0024308878b0f0610dc313867f026e07443b38652a94f34ac6a28d0f294b13e4a4ec6f10d69517671c823b28b252746bc945d09f2364417694a3801252861258268a8bb01141eb8c9f28ba23eaa4fc045289b090c403886d2899527671c80450486201c436949d0a225132a4ec0450012090ca2c949d1e460bb47368cd300b610fca3c549d900e21b427d944d886e0fc271ccd19289a090c11f80411ace2aac1788e38a89b330440088d1100e1f340048611078a0efc02d8037088a5132a4dc56308d9526621b83ee91b7111446d548f80ba523aa4bc0752652189aa4acd19052a384aa49c6f70c51524624b846aa91f125c204548d82ca04baa45d48b007200cc68c548b998200fc64b54898c1e189a94dd29b08d5521600b83fa91b7017430788daa8fb1a6c997547ba5a24e169c283ee97bf0114a424b8397060d1c5ef546d82120f041e1945905ca1a74791546b820e04246cf94591b793bce97f83f09dcf01fc0408e13288a3aca0a3c03907e24bfc03a4009828e09840044edb820e3572756c03910de219c3e788d100ee0d1c9914e658f9e01da6cbc34706922c024fdc5db0cb500264fd80090117022c2fa85f31b55022e76485fb1b9d00264fd81470012022c7648d9704ca051a6cbce7d008a365c77687830f224b443ff8807102621b4673805d085651e41f883ef1b16399438785fd0d860be41858e4f1d4e514c32d8e2b0c820d8414993151e0d39961e083bf091a3cec22d8f4709f23c74a2c83110eca35b60e983b28117051c4fd80091b2e1e0c3c8808b0dd20d6c38786c31ada3ab4a368ef29adb0114968947510022344a3d843f1d1a18b213dc43f2645022e0a389fb0012022c13d83d7008a4b443ff880710024a8443688d128d610fc46e88fb0a22142c27c82650d56365c1e183c51cca1824307825f1ada3b9c76d80170042516418881d3026d399621f93230c4e1bc4732805d291151aea358008a8ef19fc32b546b8d56365c663947504ca51f213dc9fb04f6200446881471b2e27ec756860f28d651b4314546ba8ee051a045c14713f6365ca35808a9de7051c6cb89fb1d5a183c13d880111a2189c746c67f0cb109ee13d92d08117051c4fd80090116235440492d1047e01140208ecf1ace514c1858e399c260a4c743408b828e27ec6cb808b1d5a183c313814713f6002476785fd0cfe386435f875f0ec23a1c32b8d971d5a0f64115878b0782080c1e183c50bb61904321825f1d66161470980550042022414984e705ca330411f8eb91c6600dc3ff810f0f6138662fe86c90bc6194a13dc0371981022e0a389fb0012365c02292d1100e2014436885307e20fbc0458ef328a6386413d8d6d05f20c2c22d8e391d1a3b9c1b082930b32165c1cf427b8bfa13ec2868edb1dce1a6c13d408b8c1e022c3135489895e1022202c5d10bb6195a045c14713f60024307804525a2201c43683ef0f9a)))) (q (q (ReplayFast.packedGroup 6 0xfc41f986b70d6a0c741918365042a152c2ce879903621bf447887f09627362c552c5fb293d296e52d8aa51ab2002455d831d05fe3572552c5fb008a00241e083bf154a041c55d831d05fe1d841d9819303aa04c473c87e1090e21ac1f94abb87820f0c1e28b7b16b609b45824aa58bf601141e083bf0ec20ecc0ea8e4b090e37ca52dc8151c7a35cc08385fb008a0f041df87610766064c40bd43b026120563b087ec849f043c12747f98bf61f0e022927a85234b7c1f9424f8d2a13620cfc083010a067c7438d131ac201142fd8e31020e4b443ff880710da32ec5558e1107ae0024116805b0f6202247488641049e10e41f8424f89f6143474a8b1f1d41067e0418085033e34646848cf3008a17ec083845d24f61ffc40388051002202441587e310a623441878317049e0b5c2e4868b05221ba43848d31283a34f2148c5fd06c61b2469b873b03520e7a127c107049e04c427d850d0a0e34ac69b87c31a61093e1b08d03020e0f5c1e183c5077e06a41c883891a6e1d7c5c58b69059a002411683c1078a093c12687f90f6218bc03e829088bb0a4ca298d02833f020c042819f1ace38cc18b845d020e0104004822d07820f0c1e28aab1c260a4c1b087ed12922bfc57c8eb3049a022440b931488bb359c1e081fb04062aac3af8e131d86076c149836103522a7213cc16300ed067e02285fb061e0c5c968880710da067c6ac827908ba13ec28685071c86392c3e18e4688bb0fc422e85fd290635640fd82031c96076c0d48aa488bb1c24723843b1c9d09e61498814833f01142fd92d10ffe204c355845d033e296c149827894b709e41b093151ae60f043f68b110ebe12346c247ed8bfa09fe320865a833f01142fd92d1100a214c3ff882b10260024083850d0fda0a4c1b082d105ae172c345827f05060a8404385fd06b61b241a0873b073e04ac0cf8a5b0ebe32423f6caab0a0e143427d8e1f1c4e388c3e1c5fd0d361d7c38486c888bb17ec0228abb16264b4408383d7001208b41da83c3078a0efc3ff88070fc621b409883f3033e065c5d88389170e2d9419082cd049e09343fd87b10c5e117406894690f8631f43f64bb187822f1a589c107068217ec022800907820f0c1df829306c249ec5bd8bb1100e0c8c3f1886d026204bc1f8835b033e2f242a58f2295770f045558d5505260d84589482f900e21b41f948159556382a13ccaab1aa9057e43088f8810702146d58cf902be020c6cf82791a963c5c6d183051baa36f42fb80471b4e1e2c1e0878306c22054080882f026e07443b38bca905f0f041df87431b92074455d8397176120561b0868f05ae20cc417882b113a20544708c789b7b011c71c4c798d6e1cec3a18dc903a231e498a8db7148e15842b884d91b7909e66d38da31b3e07ec1018125062e09e40c981db0086041c70d8dc30a0e04c43ee87e1105621ac5558d9b06c20b5c2e2843507e1386e384875f1c353b8616b88350ff1386e0218107155617f46cd86c906c21a2c34d82d71b7a20cc27d8ee084f3369c13c850d1c363722791c79f1cdb1bec47c8861079d296e00483c1076a0efc19081f310be294c52d879f079d386e1e08aab1b360d8470d8a9d025628ba70dc75f18f109e66d383c1077e2aac6cd836104f22aec1c98bb098f30f041df8c7915820e5455a4c7987820efc1c98399176d09e61e08b12810702146d5815f1b46367c67c827907820efc17e82ff1a96375408380430d1e31e447387e30262064c04183b298f317dc02183c1077e1adc39d83b3032607540988dc90fc221ac24683f28107375434785f70086041c1c283d719f231e400483b50e761adc55588e111ce23a46cd882b0fc621b416a82d7026204bc1f9813f06ca085402f87d10fde12340d8405f845a020c02f801484f30bf417f8d4b0a2237520afccf904f239b40af83c1077e3c8c6a5850d1c353c8e1e083bf039e0eca736c15f1b3e002418e83c107860efc6d38aab1b360d845bc8b810c770e5457f415f82be367c004831d068218ec6d38d9f07820f0c18886c316fe0d8478b463b9cda36f41d88f23061618ea791c341062a3c760238117026d39b627c84f31baa1d8c6e44e3989f2142c6de8dc9022e4b325dac5d30bc61b2231dc3411a9614442868dd51b9218ec3b1830e8c770d041e083bf176a0c3a0afc6e91b3e057c71c863b1a9538e61a08d9f07820efc71c8dd50a1637240e892e3062138e6004831d0bfa38e46de84f32906372271cc5fd1556366c1e083c30d361b243b08da713bf0d8452442799b3e002418e8cf904f217142fb89df1ba9293e2b184d882bf2aac6cd8009063a0f041e183bf0692057c5bc826d1601277e5558d9b07820efc4ef83611b4e1d841d9830b0326352c08380432615277e1e083c316f509e66cf8009063a33e41e083c3077e09e46a589df170e2dec1a48b9f149e0c2c3618da707162e82527cd9f00120c7402383411baa0c4434786b5039e238409b882b02020b524efc009063a0f0c52742799b3e002418e810700863c8ca37812f157e1f8443583f3078612ec4ef408587820f0ca2c80851c7209e46d58cf91b7a39b46ea82f90d3a0bcc6a582e528da13ec00d80271e3a02fc791c00901d221546534f1d8bfa352c02181fb0406064c0ed81310ebe1f8443583f30cb619042408db69e2f2aac6cd4e6d810a) (ReplayFast.packedGroup 6 0x1440278f650bfe00c400b81951ed20a5407684d7165e013c2ff865b0eca12447bd44d780fe0a5431785db0c7e19047ba819d1ef61d942b084d7168515867ba868d0bf208ac2b092d307ba4a9444a87fb08de134c24a84010a26108c7b944d7870a1a342fc822b193a32841ee8b3d0ad249ec3ff880510261fec46682810d6a199c3cc86cd258e232a0cec4cb0b121c6a076c051009e3d947b482950bf200c47b782450ffe201440988cd0d6e1cec32d862f0c824c847ba839101d90656028804f1eca17e42ff80310032132c32181951eea11f42b0819d113e202426b8f6f0ad70a6493d44d78c8603d4a08828e833b190c346824f1ed606747b7836d051d067632185f903390656321868d00a2013c7b285f90bfe00c40ca8f6f033b0a6493d8805119a52b20cac45709963a543aa80f50afe06747bd40ed810201440278f650062121407640f58eca3a52076c5f90532258c93d40618bfe01440278031003204246ff868d09fa01846548ca5032a241c7c580811d22389c7c3874b0fba1f7c44a87d509ae13642b58485017202d418c8317052e03b407a834105923e0441e8643051e0b645c94e2780a2018400c80310bfe06544838f8b0eca3a547c086390b5201447c5808109fa1a3408485611c4d3a460288061003200c42ff8195120e3e2c04084fd0d1a04240c981a51f0e1d9474a85b11f02158431c8e2789b22264440848508d9337e377854c920f13f434681090c8211f42b084d9113e1f943a58e271f0d1d2e0d292c8832b01440308cab09fa17fc00c84cb1f1e069c0ca874b120e11f4943849115a9241e7c784cb1f16158c2458c250f671cac2bf474b9f1e132c31f86411f161c6e2bf819d8ac6122c61241959f1e132c248865b0c7e19047c5857f0293158c612406189fa1a3408485ff006208ac2fc87b300c24b243ee87e10fc6225440288e709b2230c35b82950e76196c32186411f42158c7ce40618f6617e411584fd0d1a04242ff83f70096013c018801907ba06940ce8195034e4d246718cdf1d223a547d0829500fe239446187ff100a22543d888cd09ae13640a486b70d6a1c6c3cc85430e963fa4483844903e601847ec4e958c86196a748c1a70bf208ac39d86b711d2202446182951f42190c1d3828e8f6700c43d94e3d8c86195a3d9c7b31da9386e155881c8f6717e427e868d02121eca6ffc5ff07ee1094028803109963e447f985f51c3613c49878fed08923f743078dff1c5a1ffc40092a511a238f4721d4770c4d38f631786430c823e8c7f0807f090a52426ffc2951bfe190c7d14e1b9fe601447c885ff0062006470d4e398dc217b2716c5f524f5386e2fa81091c36190c3208fa31fc20a542428b2e9c37386c70f8fc9165e12447f88e278eca196a70fc1a5258649ea70dc299052a37fc32d8fc91f463fc414781a709220ea456a4e0b8c8211ea6ffc2990cb61d947e447b38ffe201c40288950fc6233426c92c90f661ada6f9c64d08f937261ad855e9b7b1cac3cb4d9f8abe35646c2c7a90f2d35e62d481870b6535ce2d485b31ac3061c2c34d598abe1b642ab4d558f3e4ab269bc61100b60942695c68d021e37fc6fd4d1f832616c2679d45b113d31ee307843300ba102263cc60f0866523a5e5c61127b92f2630784330c512ec63f2812e823f1b9408f4b8788aa106a552c03d006e3d622e2c10f05ae2a9493d4011970e171411f87ff102620ac0084b8785a64a3441888050479117622e8d0896d32a94968445d88ba0c2c689445d860a117402285fb24f61ffc409882b16d2340ca22928f00121e2c3c182030f22343c18e8b8705aa1724345869504a634ac032933b1a3e1614a1a871506c52e1e004800d04a6184469e4b6980120d845b4801096f715c499d401185a60b442e5801105052da6182831d1a1d2d9e46682d711820e4435b4a5b8bf6011496847f187820efca24419f810602140cf87f11c66359c020810714b62d9c3ff808b25a12d9e004928f10560b542e4825300b6330255dc5f90d1e4b4416a8aa590561ffa52dc08314b602147198009063a397c68c83c1077e0bfc767850f28923b0a52dc0851c66041c68c8009154a0c7472f8a5b0d1e2aea52dca5b15770bfc7674a5b808217e452d4aa595562aec70947f1833e020c0428009008a17ec3f88d0919e6041c5b38aa51a1d2d9e5b3851116d12d9e5b38b6985fe35125b3c0851a12041c2fd80450d1e296e52d92d096b70c7455d4b138fa2215a552c31d25a21ffc947882b05aa1724129805b192d1fc61e083bf0fe22c4c6ac850d0a22392c5528e5496271fc45898b5b16ce14346c54b678fe22c4c5ad8d8b1e761444a178f4696b700243088b6916ce36140ea8b5b1aba2dec17f8d9096f717ec02283d7001208b434784f925a235e43ff87fb0c5e18e458f8d7296b7002430885fb008a0c7496887ff251e20ac129800d05aa1a3c5ad4b678a162d9c6c84b698a1a14445ad81d51e822d9e17f94a296b70f041df83b30ec22d6a5b2c219275d2d6e1df83c107661d947a04b1395560f041df8d550a1a14447138e2d154b075463d47f18bf601143f8944d155638aa52dc3c1077e201c40287e3119a04c45b386b68fe31fc45528e4e8fe317ec022944d14b62c4c1c28f470bf6011400492d10d1e041c3ff8807100a20ac3f1886d119a0b5416b88c1025e)) (q (ReplayFast.packedGroup 6 0x3df46c744598bf6374c133805f025e39fc1868d8f02c233aa200c66908b20fc4200886488c3019430984088803017c2df812f0ab21c2473f8f751e420f742de85c1189e312c61e899309a2133c2008ef126ba33ac0b08269061a363a200c5bd0b82100c20087b10ff601f4230862f08fe3c2a334c45907e221941f3805f1eea3c841ee85bf0b7a17046278c4b187a264c26786690bb618243fd845f08ee3c2a22cc5bf084a11642ab8f3280bf16fc2de8f4b00be22d47668dff0bee3c2c24384891e7e350450f85ab0b52064c0e8873b1b1e010c4608f2107ca4c045f78e510d163c5a460c68d1ef24b2245ac05f277635042428dff1e15017e02f8ecd277622d23ddc89b0f7522d66758d4100be3b3445a820f03fa03fc07989f6917316fc2de84e317de00842ee9306916b3d2c6fb8a851b1d033e2df85bd0b8228142668a0680bf3d2c50f805f019e2e4c73f40cf819e3ccc2b6c7810f1e0d047b940cf80be01146e980431b1e3d2c2fb845907d621ac4668b931cfe1bcc35a868f05ea394202fc12f0b7e017c374933928023cca02fcf4b00be1a342fb83f3019e21aa02fca931e9617dc1f9886b119a2194415886f025e324c2df85b50b7a3c841f293011ca229fc34787e50bee0f5c46081070d6e1ad410a8179135e0b5c16a85950ada0e4409f88b5117220e442887d32806017c9cb4a1f8a2213e450f8d8e9efb0c346e94f698f7a21aa4fdc5d113f53c5e2de93bb150a16a42d58ecd0e76064c2fb86b726ce230276ac5bd1d531d7c2d44c9d81e6125c5034ae1814207f410285bd024a069c0ec856309ee2b825d8c48907e52a4e2de8c4e950f16ac64e81d6950b16fc2de851109fa3b347908a81a6c6006c2714a7f9d42363a511cbb110dd19a62df85c11e662e1c3344a218b7a170404e864d08fd26d607984971369287e7508f2088b310f4675412f88b21cec09785bd0b5111e62de85c108f211dc00c85d3254511662de8a911bfe3c2c22c8f170b823a8451084cd1e4111662de85c11bfe3c2c50f8a93150a116453f4a1f9b1e37fc785812f0b7a17043af87651e96287c9dd8ecd0a222a1c510ca7708b22a0250fcea91b1e07f410285bd0b8235040eb81a5143e288c22c8a20825f04bc79f85bd1ed22a42097c12f1531298e2df85bd1da90a46022829094af124c1f9412f94ae3cfc3c48781025e298c3b3412f8e760b9c3b082fd05f639447a58d8f1ba6041c347850f0bf201040978f79a6ce1ada52bcf3f0f121e0452b8f790ece0ec42de8a251522163c5444f799e7e3de42de8a9094af3cfc2de8a5714c6289454885951531298e2df86c30d7e2fbc2ac8f211e6613ac5444a579e7e1e243c085bf03fa08142de8f7d1d520f540ee81db05f23a841bf8f2114ae1b0c2ac8a471e663c2c2758563150d295e2de8f7914c6295c1c58a929efb16f41d88a911ef32a647b4c58d151119a628a8ef081ab03543344f178b7e2a3a5c9c0451725390e45588669727099c6e94749a71e1d2229fc5bf168614fc2a28c4a96873ccc2228cdc967b1ba42df931c8f8735042f98b43167a34d43e18f6917263c5c1f8886f10ce23443e78d410b7e170464d8f7926ba390c6914f79993635042df85c11a02184402d862700ee01d42a184b718812e4e59e8d350f863da45c98d409ed313b47508d2e9e2f00e464d4117822e13a25c9c3d71726234c43688fb19351f0e59e8d351a822d0c2f98cf70086141c1f8886711a21f0c6a486ef17251f0e6a08b3d19ee010c5a185f31a6a141c1f8886711a22e4c67b8043168617cc69a850707e221bc40487e51e2e1e242df82050dee344417f830305da04bc0988d1719fa0dfc2a187c3071a2f3278bc5bf0b7a040408481071a5e343435384e89d4316fc2de8f68967b350459e8d17168617cc3c0878f1d4201140218cfd19ee3c5c1868f738e1e4ce2750cd41168617cc7b98f791d420fc27bccd410be61e043c78f7919ee4ce4374870f17260c3446a8de119f93de628884fb1a9234bc7bac69b17dd3dce59e8d17168617cc2df8f1719fa4b4440088d11eca2e4a7b5c1d70b553da608b84e29ecf16fc9b68f658dd2156278bc30106060ba467b8d491a1a010c2888b678d1e041c1f8886510de21ac41587e516cd3b561f293009c3f1d940e985ac967b2cf45a18e1f0be60fbc750c86711a22e4c748c6e92671390e43388d110de1f3c43292a111b5389e691935d1a01387e022804319fa0c1c67b4b3d9bfe2cf464e8d3a9bff16f42e08ca58c8211da64ec5bd0eca16a25c9c5f30b7e1704a1c8d2326ba34043088629168710fc64d4b3d890e124c6944a178e6e06441c049af8d261c7416b496380de4de2483c3a72669232e3d487148e2f1e9438b483da786189a3efc43b0be6524a38dc1f526a1199e4d78a168ad30d7c147456180ca094226bc0810916526a0cac5cb09b103d614c8e1e81db1f5c96e4061809e01847bf8051009e3d942ff83f7084a00c407684ef09ea3de47bd84491ee63df430781951ed203d47b782990bf249ec40088d10c86390a0cac04f09de3de42248f731efa183c34680511eca17e4115803107ba0a54a30804f006210940288f6509de3de47be84491ee6183c27a8f7b0bfe006431786391eea11ec24a865b0eca3dbc12287ff10024a84468840900ca3d9c2fc86290de209947b640ed8d1a) (q (ReplayFast.packedGroup 6 0x36546c48d6b0a1617c401f8a5710ca4a9424580810a6e018c24b846880c7100428585f1007e295c43588cd10ca4a841ed8c750b7e16d42de85630aca35f41f293011ab608c4347942d0dd61bb43fd863108be2324452853f0a2e14642148063081114fe2df85c1188110062df85c10c22183c6a9935d1ae1066e6ca8d891ad6142c02f87810f1e360c38686ef18ad03ae6ca805f0f021e3c0758d830e1a1bbc39f40eb81d635f42b180a1041e07f42de819b194603fc222853e8337028410781fd0b7a17042248d71194603fc64e40eb87be02041ed85bf0b7a4c046ad8bef09c608c42ee810100424c1c6518d710066125c02e87b510e631ea009c19d0142083c0fe85c10802004c75080eb0336159c43e844901fe287c0ce8401002603ac0cd856710fa1eec27a87ea90fb16fc2ab47eb8142083c0fe84491dee03fc67880cf892e03cc06747bb833a100453f80ea8acf3a843c0878f0b7a1c342b387bb0ac613ac62847bb9e4e1cfe2808c568acf16f479c8f1509ea2e4a0cdc401033a03ac7508e91033514fe07989ee833716f40cd8f391e4e13ac649419b80be1bbc78a84f514fd045e08b86f10dde39da08bcf390dee3a12075cea11df63c3c27a80a1041e07f44d740138802067402f81171d42004c1eb85f3007e124c0cd80eb1df63c3c279868d07e6219424d87fb045608c46dd82f51c81126e2df85c10c22183c6fa935d1db103ae249803f00be17cc1eb8ea10b7e16d42e080810f763234793873f0a1610fc47d80eb10ca21bc43392a1251e4a943e787d911a211b423580f10aca126c76f935d1bf2184402d8bcb04a2505431486270da2198c09f86ed0a7d126e307805d0936159a3ddc493007e13cc26b887d07e51cfe7508cd683471ba4a1c419b8802067408b801300be3a842e381a31df63c9c04086310c6a335c75080f30335159e205862900ee1bac376939d2815066e249850b01d600fc2f983f310de1f64078843f10ce234464685b5016a066c13d81470dd61bb402c92ac81d710fc2f9805701d5068e200819d022e2a1400940eb81d6051a078c493007e068c07880b4828b1fac3bc40139d4214dc02f85bf1d6e3b4c75e85f10d1a13d42b386e90de2398c2ae873d002605141808dae8027158c1ed84d71106221444d87f70026136239ec5bf0b82184430786b19bda4d747584145990a017c37586ed007a13d43468cf30c6216d431a88c9114a158c26984d9028a504a2b3ced31d423af427a868d00be17c464285370b6a159c3dd8daf04561ac42e386b5252a238a358c4f50ac61a342f883db09ae220c44288cd11361fdc35884d309b2182c306860f0e7a1cfc0a2938a8f7717c43dd82f51c6d1eee27a868d116a225447086b48acf3b4c7508ebd09ea158c02f87810f1e10942b3870f0f763ac42198cc48f773a8475e80810b7e17049ae841d1bda01541168cc500661eec1758e368f770f6c45a810f0f75045e200819d00be1e043c7870d022e3adc7698ec10dde14042b385631d423af22b3c5bd18a114fe2b385652559045e3c7819d0f021c34200805f0be600fc6128a5710ca4a8408b8a930dde350466e805b0a7e03cc0a34d4180be2cf47808c7919b92cf62df85c11bfa4d74772411780be3ce421d803f0be6309452b8f0f10de1f3c3c787810e1a2a4c6a081170bba363c1ff8451167a51fc6784d8f8b7e17045c38ef69a8316f47938c938ac6313a612c50b09fe3ce260fc5bf0b8238249ae8ef695272a4c7878f3909fe3a842de8f271727158c62841178b7e16f408b4a938a16315a200c19d080113462df84250ab91006200803319c910067a28ea11e361a3402f85f11e0a02045498df71d8e13e424485bf0b7a17046118c25183e0fcc268845f08022192549c22b0462373417a8e4c938b16fc2e086110c1e100e700935d1dd5067602f89c526e62a4c0ce84031d8d260e3b08ea488034a941ed840108d5100e244803f00be17cc7ba8f1b01020f6c2df85bd0b822e4c6118c25183e260c1f984cf09a2117c43284018f621fec02a840308012e4e5c984891eea3c6c2df85bd166613345984b93861a373414a82991c523a942fe8d40833b2a4c0408f750f12122c5c985f3007e0674649843707de21bc3ec85fd19d602e41868dc1052a0a647108e991a831d8474a4ceb8b7a163c6184c938916309a0cec4f303392e4e2458f750b7a3af42b18c309693190c32a4a939eea3bec7828eb7150b124c2798c2694ff158c54949af81fe26bc6684a1f99ae3b7c0798497141127167ba80a1041e07f410285bd1b1235dc0ec8d7d0ac6287c53f8ca301fe03cc4e24a7f9aee36247ba8d7d0ac60284053820f03fa16f407f8a12943f158c2de8b48940f17d4502c03d24f522d62b1824e880318249838eea87fb16f4097c75f0b5d017e1fe8f3300be3dd4790812f0f021e3c2008f3f116a13ac6c78a03060a1c52200ca0500be10043348ecc9407315c2df94008cd329140fe82050b7a4dcc7b543fd80be100476686031eea3c8410785bf03fa17042ab84490cd233ac7788d8f009e29141fe8d4101fe3c2c0798497019e280a502c05f116a0c2c6c749af81e6282a4c9c5bf189522d609786691e66058c675466980be04bc2df855919d61c240b08e7e8803017c7ba8f21080213cc76a8f3e88b34e1493d440180be11642008043008a) (ReplayFast.packedGroup 6 0x4e246b5473f802633dc02f80071a9e1cfc9dd8d6a8e7f16f45238d770bea0114240947a81d716f42e092f8800f017c00380eb0dd61cfc5228d6b00c617cc7ba8d7d07ba1814200875f05ee196432d8d5b0cfe18bc11886952796189a39fc26700be1bac07580070f021e3c3878d951abe1bc402485bd0e7e07541898a631afa1a342d485f108021cec35993bb11c635ac468806326451cfe3c4878103fa08142de85af018e1d940488d6507aa0e0455446eb81d6001c334c5bd03a216aa2e7c43108523b02075c01319ee099c02f820b0f021e3c6888261067a3404186870f1a9203ac3788d23061a35247508d2f009a173c5cf831d05ea34322e7c4f909de347469a86070b9b11241fd40eb9a22017c7508d2f0f021e3c3878d490de2173428a80ea8b9b3a8469785bf189a13bc075d3391a69001e00980071bfe03ac6948f05091a4eec75b40eb8906120469d93bb1d8d001e00985bd000e33dc5238d7701d6355c2e686690112173a334cd9500be1e243c081fd040a1e3c17782e903b635941c08d5f07aa2d2a2e7c05f1b2a17c46ab8639045e0f6c6c484010f12082c3c085bf040a1e3c2e08d5b07061a3c2e7888108d6125c6b8935d1aa60cfc3348d6505f6357c38786f1063a2ea2334c7890f020e143a183610ece2f522e6c5bd002633dc5238d7701d6355c0248d890c021e240fe820505ee0c246ad838303b635941b085cd0cae176c2f180c70b7e16f42e0801f004e4c1c2748d711afa125c2b18bc28b9b004c67b824f858a0312075c0490c021e24102864301220a3c127837f05ee03aa127c64301220a3c40e83a7074a195415f92b681d7190c3c4878103fa08140ed8767256e0b1432a40078c021e243c08205060e001c32182f5061a0dfc3b3828b057a1952003c0070dd603ac18382050f120e0402f87810f1e0c3417a83010e1e1d9c9dd8d071a2e352468686691a2103ae9dd8d3a800f0c1c02f85bd07ae17cc21b87c301d6291c003800500720c3417a8301049e3c1471489c51d4a3d1472686390d1e0d84770424f8be61cfc75085cd09e60fac4328895049e1bc43468a4f1cd51cfe67886ed8be6142c1f5886b10ce233446892b28dd70c1c10287890702017c3c0878f1c2e3b1c745830d05ea0c04769870f0ece38dc73186698e860d843788bd681d70c1c02f85bd01d610dc3e1886510d6219c5238895119a234418682f5060219a44e28e7b1e8a1bc499146698be619a4750824f0b9a142c378868d0d6e1d0c72e424f9e1e3c9c72c856309e6093a334c5f3264650e42e48611183e142c9b64635804e006409b40b9852e06ac05c4631a7864c8a2b3c05b121915961638265056d004e6ff80128a2f12dc59d44618532281a22fc49708c1067641582d2833710fc46e40eb8be65262015c43f1d59004e07580131bee117c2b2805f1bee145c7508789040a1e3c2b3819d060e1804186826705ea066c13086a906fe21944358867251e2334468802b1d0a39647048cf1063a2f2a015c7810f1e1c3c02f8df70a2e3a840159339022d00ae02f802b0c6210fc99185c90c221ad427c8df88c6332fc14b8cb28057017c3c985bf0f1e1704321802b051e182430f801f0c52109420e419d8b7a387c2b3819d1d42370402f8df70a2e36a414b8d9d0c62066c6ec886b09f21a3446686b50dd21bbc99c8dc68c63190c3c482050ebe17f417c865506fe0af4145419d9daa067213dc6110c4d067614c856700be37dc28b8ea10b7a066c0ce8e1f1d55067643588cd00be067417e886711a216fc2e0863128723a3c9ae8de70c2209ec65f46318dd21bbc99c8e9e833b017c6fb85171d4218c474c819d1cb918c62de8e1e8acf37dc75085bd1d6e0f6c04085671b5e0a6470f8e8a8acf3af411d82f504c238dc2b38ded198a08c4087883300b61efa28bc5f50c61117e00980eb1bee017c28b856508be18c62f985f11b5e0c347694565807e00cc662445f802603ac28b845f1bee3a842b288651056159c2478b348b9b3c9c3788e708acf3af46d78e37021e1a5413382611cc60b5418e8dec8acb37dc75085bd0aca159c754819a8acf121475b45658a2e37dc050805f041e1e040fe878f293236bc18682671da61c3c7318cc501fe1bc407989d88a2f3a842de8ea9007a017c2fa8df70a2e4b7c0cd4517807a017c2fa822b08be37dc75b8ebd0e7a38dc1ed8081021e1a5450387ff10561ec43fd82d70c5e18e41af8e1711e637b402d8cc48337145c0cd8efb09f23c3a0cdc05f0f0216fc3c7848903360fbc386853f884a155a28bc48f07e51346308860f08db36649ae8db488bf0be45318df708be0bd46d78dd91b8213e459f445f85f237dc02f85f5007a49ec40288cd100e21b453187810f1e0bac387845f03363bec7358f0f033b1a34a52419b891206741f784d10335117e2fa85bf0b7a3b4c75e8e630d1a1bc45a386b4833b122421d83ee83373b047808f391e2a13e45d8414583fa08142de8a8681e316f433487630b5103ae6bb80a1041e07f465180ff01e612144fe4063887e328a009c05f0b7e16d42e0819d002636246bb8c751b2a0f6c040848b0be203ac6b5803f0a16295c432886f10ce4a3c95287cf0fb223440cd85370802018c23685cd0c6218d422f8d7126ba354c651805b087e03c43d8932300ee094c0a186eb0de21bb40a2816c88bf))))) (q (q (q (ReplayFast.packedGroup 6 0x201a2e6c5cd1eea18147a285091e59181628785031e7117362e6850309ee3c522e6cf1b09e23cb224dce7b19ca00d4a3840cf81fe033a18fc31f08da126c2f986b100a217bc951449b893637c418f826108d913a60b18a6c89370c7c236800713de16fc2e088b909360f742748c1f0c0a1734501801700a2107435884251525280e18f846d000e13a460f86050b9a22e424d83dd13de280c358843f152723ec43388d115264ce44f7843f01961ba49914a9393de2cf40b1845514d9280e4f783fb08922cf4310c1631511173645c849b140613ec59e85cd0d6113a645c849b063e11b400384fd1172126c1ee84e90dd21bbc31044e98d560c7c23689ef01961e043c78c570e1a13a431488d310da23ec3588a1f8c0e173602885cc89d316fc29f446d8b7e1704236431f863e018c2748ea1093524363fd92d889d30f7418f84e900c627bc486880710da23ec6fb86b0921b37ec4f746b18b7e170435844e98026243403189ef0b7e1704750849b143e4d745498b2309d23ac2591c013121a018c750849b0b8216fc50f935d26e62a4e60f84f927763ac250fc0631d42126c6f88a1f183e13bc27c8b3d1bda2a1e224887c943f004c48689ef148a37b4274c43f11090c7e2df85c1150e2cf418f84e9093613f427d84f7183e287c9ae8ded0892180ca42841c943f3ac40788eea89d316fc2de8f7509c62fbc60f801b00421774288930726c63ac218fc31f150e2cf44f78b23143e09944d7431f8212041c274849b0d4e0c7a50fcdf107c227bc01b85f525a220044688805119a201c43685bf164626bc54984250aba1ba43848c1f143e1ad2549c0cb0b7e0fc43148ded0dd211242ae4a8793de00dc2fa81631406381418f8a6309360424a1e4a858bea2c8c0069478940714242788a0294ab37bc96844e98b7e16f4080810909d2126a527c7610ca9287e2df85bd0d1a1a3c24d9301063d1cf602092d08ad30424278948c89a313f435a4401905608c43fd82d70c5e15a218fc5bf0b82287a065c60f0c22182418f8b3d08021cf42688df104ca032a268c5bf0b82112420d44018c1e184420084d10a2213ec501ca4f183d13463078611063e2cf406584d1183e1c24310d33916791346307861109a210fc4f744d18802010c3078611063e2cf42e185c91ecd10063078611063e2cf406585c3000e018c2688ea10ec6011424d8c1f09f251cc2e185c90c424dba18fca030c1e18442008c1f0dde14dc3c787810e1a0c7c5454a038f1e14dc3c084010e1a0c7c50144018c1e18442008a4f9eea126a200c31f0196183c30885c306060c14268840100820424a1e816313dd0c7e3078611149e307c7ba831f093613b439e4a4f8c1e18442778509149e126a18fc60f0c223dd424d84f10026291448640cb8c1e18440658b3d063e004c4868a5509362a1427684ef0e7a291460f4a858c22183c4d780cb167a1bdc3c787810e2a280c5454a7f808a10eca394a55863e293e7508062943f38ec9ae8dde863f032c3078611167a26bc0b2878f0f021c5437b8a968197184430789af0b8616fc0658a6313de271418f8161093604242ab8a4f0e7a287c59182f709a1287e22484250c22183c4f780350b86287c2688a4525a2348c40380f30f9a01ea527c10909f6334a24dc5bf0b8237e49ae8ede863f126c03140cb8c22183c4d7849b08020c7c06580351995032e308860f135e126c20089ef02c2032c268831f0f121e04102878f26721c3c50f83090d860dfc7478a8d146e0e3c52a4a1f8c1e3dd476f84fb0e7a281e0289362863f18442e186090b7e16f42e0935d08364c1c6ef8caf084a1124010810702c21cf455f84fb09c637e2065c49b0802184430789af0b8618242df85c125a2201c3e680cb26ba32bc0b08a068197184430789af0b864b4440088d1100a211440387cd0fc61ffc415849b080217242df85b5191238ec08382d705aa0c7c4f78161025a4ce42ab81770dd21094316834f00f651e43d083890432032c58983cc940f16fc2e0841b260e109402a807693df16fc2e08ccb26ba32ba24dc1250dd613442df89c50aae109424d49c58f0216fc3c7870f0ab126be2df85c11cce4d746f1490d8b7e170471348e1a51e1f12464c2eb00c52296022947289a316fc2e084d0910b018c003801300be16f4750849b1b8233f452393731daa36ec6d78dcd0be6121c27983eb10ca225445a82f91b41220e048828c8f87190c43147638e124ce239fc7cf10f5126e031805f0e7e126c37493730e7a17d431488d510124b4401b8cc489371cfc374801300be16f43e18a470935052627984870291126e02285f525a2201c400886d11a20fbc314849b1daa121c4e2473f80be17d40318ea1002616f439f80450f864b44523880710da0fbc1f88ed50ec613cc2408f048e7f1cfc031805f26e617d4750873d1d7a37b41828e6305f238dc34a810f063a0b544168831101a2014129800125a11fae01b805b28311eee9b980628e7f018c75087bb0e7e4dcc75e473f8b8216fc9ae87bb0e7e018c00987eb26e634723f5d3731cc64dcc75885bd148e3adc02f8ed51d8e158c3f593391d811fae2df85bd0dee145463047bb80be17d40318ea1002616f402287c325a2291c403886d07de0fc476a876309e613b499c8f2c8ec73c6c2438efa8e7f0c14031c05f002633dc39f842500c6) (ReplayFast.packedGroup 6 0x11f2549c221277d2a1637293d8864b1b4419249a99352509a540c1870b05280e9198fd7084e3f3a4f7c1ff03ee07624d4c9a9096a12fc62249a9941212cc50a49938f2a1e342df81530a66262e0348210916b49d44fe84b5184122164428a15097227f2442c4bf097630ca12dc25b067921e65f584b517b91eee60e8c590a8e2a623b1c7bb10f21d8c2168fd290f321e43ddc4390f7521e63b18fca902f184412847bb888a10bc91a4763886e109c7ed445d88ba3462376c5c101b60842358c21d02d9188611a83e10c3a4bc22e7c219043e08744d445cd8b7231922bbca970a7a31922b1c64d013a169c23e453f8ce617b228ac787254d13a634e86c889c7026c2bb847c89af024414744cf8f461c3224dc72d05b20e9c1bf81ff066d11fe11183d488c708649cc4431868a4f82131c0411181068e37886ec819f1a3c16a401583fa08142de801503463dd413180cf1a6a3c54009812501e2076479681a7086211466ff8f008863158c2458ad8819f068c7ba8451019e03c478d40cf863e10c406781251109033e18f8015086214541ff85bf00c6033c2298c0a88a30c7c22884eb0a2a264a228c2631eea34bc00980cf0c42335a131d3bb0347005418f85cf03462212120d2f91e01068e0678015063e173c1ff8451181900562df80150a7e221200ac1a30482098c6d785f51eea3af406781090082005468e80f51d161d8423184658082205a231c5bd0326069c2d68ec6802b090413181a31b5e01047ba8ebd0212033c2fa831f0b7a291c75b8cc51eea005475e43fd90121cf20d1c46307fa098c067831f0866068c232849708f236ec54282651cd511962e08c3c88c70c7c1fe84331109102e01b92d087fb1eec7ba8cd70c064a8c0258c9b01e211e46728ae119a1098e13081a28483098c120840b07fa0c7c21485f308fe001c0678043021211941f8886f0fca32fc2318c9a88ff098c20583fd063e11fc18f84290be6033c021810907e221bc3f2880925a236a42318cfc84c709041fe830904c60c7c214888508cb00e418f84290be6033c779947084c70c7c21485f3193632ac009803b25a2033c97a424188160ff418f84290be6032c13180450ec6344400980cf02120fc407a886f10ce397440488d10482189c707867f064f17f43218a4e84c70ff418f84290be60c9c67e8007019e010c1314327863e004c067832688c7069409843278852032c2f9801300760c9a205c3fd1eea068c6978463002600ec18f84290be6033c1f8886f0f9e00eca388cd687fb0c7c21485f31eea068c1fe840b019e010c1f8886f101209849688dc088c70994738440b8be616fc00380631d42118c6e043fd88ca0c7c21485f30b7a11fc067804302120fc4432886f112a1f94404813125a2064c52383fd081511fe2148884881736ec6e6840b116a0bcc6d04465863e10a400380430be6033c131c3f110ce23440658262881737340d48da8864f0fc443388d104c73a4431441a38346001c1318dfd00c6004c6808ea11bf2102c1938e0909f24eec6f6440b84c637f40d18063002634040038d991d4237e42fa831f08ca382434693bb1bda10a42058f6688cb068c00382631bfa0c9e3b182688347033c18f83271bda10a420585f307e2219c46882631bfa068c99c41958ac6065426b4327864e37e40678125063e16f42e084791bea125c61d85631c024eec0a2401580ba0f6406585bf0b7a170424b898b187230ec63d84cf10f621cc00a84650ff90c9e06782631bfa0c7c10585bf0f1e16f42e083e509964c0419f8f7517de138c4e285e3004e0d0423f8df5092e30e45cc86d302960c9c28c4263863e10c4131849b019e13a4657449b8b7e170400980631a023a840758df91bea145424b8c068817010c02280071b31098e131831f07fe14dc225426384c64eec6804263881637d418f8013019e098a205c31f0a6e0ffc23c844a84c7170424b8c3c819f102c7ba82630bea0c7c2df80cf0a0e13ec2318f14819f102c7ba8263008217d4067831f1d7a13c476092d11d22200446885f5019610b4314440b84c60104067831f019616fc2de85c109363b4c27e8ebd09c62fbc08080270d16178c23f8eb70816331224dc2630bea0c7c2df85110a0e3ce4231cf6528e9102e2fa822b07b2017496887ff25421ec43fd846318f5098e067840b04c636bc2888dd884c7126c2e6851104c638222e6c2631bd9126e24d8ed30a122714760449b8a22141c4e28f388817126c067831f1eea3af46e08df90be6010c2838f1504c639c42058cd68937033c18f84fb09e23b041ff85bf089e155a205d33902c21ba448740cf8bfe0c7c2df85bd267a102c9388a81019d049e00d9362819f033c66b84fd01e233c2067c12524da11e410781fd024e33f46dd80cf1b81049e02e843307b217d4093941728fd049e2fa822b0196058c09392d10ffe20043d888d10c521ba499c8f01010234d2205c5cd0d6221e420584f71b82335c01b843300ba126c03b81610ec639c224dc7c5254231ec24b84791df5102e2e68879019616f46e68f1b19ca17d4219805d09361f143e792a111aa31ec2058627099a12bc618449b8ec6126a43cc8791e8a13f478d48798a1e13dc79346b18b7e16f42e08f7509c62fbc01385e308fe21e42878dd919e21ac478748799b9a339478286b1892e37ec63d860590f2)) (q (ReplayFast.packedGroup 6 0x217446c87870efe1d9c2c482c50576197c5a986ed144e4ffc1c9843d155a403482d906520c6141453f46ed90be1fcc42d88f11f163df476980b10dda2ef41368b6e96a71e7c7b383cf10b2206c42d8839058a03fc0fa9327266a09ac1648f790dda4ffc1c9843d05362ab60588c008ddb216440d885b11e21e7c7be8393053602c46008b95190a30ca197c63d058a195c2ff8caf057617947e5863d058a195c1248b53068209a41a2834901fa1e7c7b382bb0bca1b1c3c68a511d5235f41c283cd10be216442e87f310362364748865f01422ab43ca8315065e1bb40b88f9d1f452d4e07e863d0576220c3cf8f67058a195c2f280db0bfe1b1c65782490baa0f3c42e88d916a60e9c7c883511f960e14050879f0f2a197c2af85d7263e289c0aa86ed02e23e745b24f919ece0b147c88fcb889e3c3c22a4fa383622ab65538abd155a09b414d4f918f3e0f3c42e88d910be1fcc42d88f10142197c7c88fa11f3a289a7d0c79f1da63e767ce86850c4630342cc8c009f3b31542cc8c329f231e7c7c58a2708c63a6452c4f8b8f3e3b4c2318b7d177232145e84ed38f3e2ac45688c8515dd2d4e3c3877f0ece2d4c6bec3511ae209a41888047065e3b4c0634a27944e1a142208ad0944f35f45134f7d8f3e2c1c5948c8516993de65128d6515612d4e2d58e91142e1e4e3c9831695eb2bd41c98b529ee7188c3424b27946604ac5934f6b9ed61234241920a9ed7486c240920e9ecf087410c8a2495672acc1c5839715792ace5ea838915e5152e2a58bb894532acc1a18a288f271e4c1724f6585ca0c5a7a5c4311751347630a8d1c9e7f35842d4406580ca094a629c59b26891f963f288d48f331e7c3cc483b904e20ea4f5c59d0b26166462949e1896231124dfc21d042a26fa4eec1c9044d26ee09084e6935b26ec4d68349068e27724ddc9eb13760d0c4f0487990f227a274cce990a961524606480b8f0e1e344054a1b943a0d1450d4f33a13a00f47fe47998f322fea68bca7109662a0a3c9c7950f26046468b4f2d8abe175a2efc3e10bbd0e465648bb307222fea793c5ff089d3c8682f92190912483278bc51d089d3c3e20685588bbf0f8c2ef8f0b81b6129a77dc79f17ed3bde2578ade81b303640384ef39de611142168fd69de73fac217924e9de3096ca03443d887a10ec2238fba887b484421e8fc69dd7185420d45e58ba21792770ca710692306a5c6c141027e2e32702ce0f1c093b7e532821515913b662f98c748cfb2fdc5f584af17c917962e9867c8bbf177c2f24ed38f2a1e4c766c08f011a084275ec069083d3ac604c82109d5b13ec47d4eab836e031a754c2d9120e07fc19d4e9f802e007c0634e9998ae151c60d4e91808e031c01381369cd70d1c7354e8f8a921e7c1a48e7e9d170d242a48e589d0b191c1454e7f872604ac2cc81ae804b009437e4e6b8f3208542a4812b0d5e39425c3cb870895397650b85aa835f08540d783ca9cb304ac10e83970b3623ac0d7c85b10be1f9c3f981ae9ca304fc3688dd297df0df45f7837e9c8306341464dfd969e37f459f45e58bca19f271dc63d0ca938de0c283a505b20dfa0d7c1af02d9389e31e86569c4300dc4388bb08a7f19dc29f42e185c20dfa642c6231909387e02381369c2f1dfc3c6835b0d7a1c3a581cb1b06862c0a707c3e507c214b2584cd971611257e4ad895f0bd938260df80c685bb0b7419d4c85868a3212702c65d0a6537f62a48a389bf3005c12f4df58162118a073c0e7042137c604a828c9bdb4cbc2c3480b8b0e07fc29a41e9a42e48c4909918303d2202ca1c4de7821211926f1c397154d32be1ad8cae9bbf169c9bd4dd3804a1bea6d4c36d051536660548aa09b2b0b6496b433f82aa0cfa28cc14b0a31363e02e94410e7f1cfc03a4d7d9832152c6374d7784421bb26b8c351063135ae16c89069acb04fc19247b580ea1f043da4d5f8b0a15fc0c5932e9ab71b3c28d4d57a6ba113a6a9c60f270d352602e8c9d2911350695581569a5f12cc5f54d238da20d1c37e4d1d881a19f268bc11d042134362598b3a997f06440c484e6980700dc5d8843300ba21c22b0c15506791166022845883d3184c2b041b5997e2d3a076c03d01da51920d9c1b303c606d20d7c1e9035d2f665358bd90692300a683c1910705340602d8c7499ef184469b880b0c4d33ce54a854918a933c60368525084133ae3e2807499a7202c1294ccb8da204fc9564cbf8a862d12595cb2b06922c6a659c345145932be3bf878d0d8a1c3a651c373051d07560ea80c4993b4ca403a4c9380ba31d2646c027017d322612a833c990b1b4437e4c75807201d4630d2ff11b9314604880c2980f20dc6034c4d90da23ea61dc38127ee063406348e1807210fc02d8d3711c201d261cc22103ad309641e83ee983f041c0674c0791da1bea5f7c0990519230627e88c08b8b1a542e24bd78be2527222ec08508b902e603f80b894ff17cc53f40f5807a03d22bbd34d0aed0a462fd8290949f17f4527471787821c5a3efc6110fbd1d2e01d874a94af00fc52b4b238bf62c8a12dc15104b52f0e1c9932c976300dc7164b9f8b3233aa552c04515492e661c8940e972708649be48fb87ae23ea461c22b11851bae09286ea9697036c94c4b478b7a4a1a591c04507dd066e2f9819a95c317ec286829084c713f41314ad98ae2) (q (ReplayFast.packedGroup 6 0x453e27a914ea5bf142c96ec4f922c54b6e5918869098113262648869911a21a2969c6990d2e1e5a73bc133026a4d62739ce771ce60842967c6d70daa17b2966d3b702d94b1e6ac870ea587190c26b52c18f560d6423f52b78f524d8436a86bb0e1d4ace36c8d5b881a245410384aa8d9f0504367879f079e216c3f388a311e21ac4a0584fd0df5150e0a085431ab548ce16380e50cf648ca23fc3ab08fd4a5696d8aa8a51b10349f85287844230e43b281d8a4ef1e9439487970e564bb203dcd0f091e397a03cc07b000201e293ac3a527ed2dae30c87968cc319843318b6aa4cb181c1fd524f89e6142c9325235846a0ada919c4a9264a0ada20ec0690839485e10f83cca41b010496892c1025940ce819924c909717442ed865483cb18fc32a41e3870e09b43d0866303c60a9c0f281eb27d9078e41188211096215c1b581e32631451600a805e9bd308ac02d8de904792ace1f0914487232acc1c851ff8a223d2a78ecc1d17ba0e5c56842638bf2098a039c03500e53bee0e88f1c94531cb451449bf843626fa3cec79d1df50b7636f82dc9acb0d1c6b24ddf8e56377a2b0c6e50ac104ee09f813aa34b0c3c3b08314a3071d943af8318836b06d451c51458c2a17b288fc1d11d21445e2bb8c5728022a225e9cb1d17a62a8a88ad20d200a4512542c40d1509441648191850a0e13b487b50f3a292418c14a91a8980b12bc60244ada4ee12b284bc7870f1a14d40ff8582a06f164c6274f919fae40dc7c88297202a13e480e503785320a4c81b84f9207d40162fd804528f52f8e5f1839315a93fce802829722093f5e7f98fd6a067499427d91029fe70a4c14c90329cdb3fcc73690a09fe713e4288909a9fe317dc021851126d61ae27f6c13f02822e8a7f4c5f50866017443841af825606ba7f3c4af188d2ade7d984452405280e5018ab68bcb17947134fdd8d86157a1f9c50b07e510a67ad84291ec134960448d249fb713c428192629fb3142428084ef21e52a761b08a9c9faf445414b900e9f470a64149901e9f43417c8a2829523493e761b085c49ea70a4c7a94f91a23e445427c91169f174d7c7054f818a1613cc7f34f7d875a4cc27bcc2971f013dc62ff8e269ecf458c84f84fd22dd3d2e3fc85fb008a4bd2796c5f722e13bde85f90cd09f2431276fc10909f62afa76cc319022a0c42195c31906560c5a769ced30a2213ec8ff4ed3a3d613f48f14e999d323dc47bb84f91efd3a6674c851109f63f9a74ccfd509fa3f32736c4fb22c9390634686b69afb453c84b84fd22ad34be60a853d14e134764bf89850972268a679c67325da3c2a659ccb31f8e10dc7dd4cb3888a10e49084ac380b621c601b887125a1032624e80c8937717ec64946a78d4e26ea55bcab715912a865508ac316360e345d64c858a3a155a587cf671dbd2c265848a30944f289c60c84ad986612b46224ab797660e345904aa195420e4c1c48b0e95432a841c38ab698cb08cc123802e974f3bdc5774a3d961232cc51e4a29874e0e02426cba71451209e6328c3481ab213441380d498cb29ec2a48c2697a70e241c98b1097530e345d74ba78692286a5bbc12b151d118e5688463177110c62188f4b06922942595cb2b14652d4e87984f921c52c5602e8ed895eb17ec6804af18bea03b254bce9914e22a242a28a96955b092432b4aa98f420f3a22cc5fb08b129361a28349149905ae10e816a94ff2e9c1a18a94822b045409b4a27a4ee49cc600442b885641ca453c235046609a2376cbf71a5e2f72197c63d058a195c657832f05760b0431e86570f2617fc376479397ee2f9425c8bdc8d8f207c453432f85760b1419783b1044218f43c3877f0cae09242f286c70ece1e4c18c81d126091e4e3c3877f07621b1c3b382bb058a179406d82490baa08841a89305110607449d387929407280c55e8387154d237e361870e8d0b1e8434288df2631280e1c98389162921763cf86e90da210c473646ed889e115468e85588cbf50049a68a8881db0a54076462396da09b45dc45dfa69e390499a454b83ee081c07f432f8c7a0b1432b85ff195e0aec2f282c10f1a0cbc2a5885b1146177c227845507fe103429b8b77169e2a5c6378af1186a319405881410a3620643698bd317520d44754454b9ece152c1a08f4b1d522aa498c8c6e8bbf31bc9ef8c348a970f241e787a115e90cbe15d82c50c7a195c2f285ff195e3f2c197879f1ece0aec162863d0cae179406d85ff0d8e32bc12485d90cbe1e342a58385074e0f34145885710ba212446c86ed06820d241a28a5114060bc42af86230bbd280e19d81f701fd177e15d82c50bbe0c5416480db0f1a1c6c0298ef1013e12742398a03144d1bb67b3879f0a960e141e6885d11b232bc162865f0dda188c1a88f2c944f2ee49738c168ddb3d9c3cf854b070a0f3442e88d9195e0b1432f86ed0c4733cc74c86850c4629c2376c2bb058a3d9c2a583a70f3e0e141e6885d11b2216c478865f1f421bb22a5c79f1ece1b1c12487870efe1e343b385890a960d041a48345063229440928ea9144a29fc1e68a2710bd29fe1c98389145d289e3f98a5926ae28922a5c7870efe1b1c3b385890f3e3d9c15d82c50bca036c65782490cbe1e341e7885f10ba1fcc46c8a7f06a23aa46b881250abe175c51393ff26ae0e4c2a5843d14e129fe3cf8f67079e) (ReplayFast.packedGroup 6 0x9d46eb8eaf1d76068c76284831d6a124468d8a470af2174c977849d190e13546c985d50bde16ec2db85b509ae168c39d86590cfe1a24263879701d214a473a44d78b3a1ae2269cec51b2616ec2db85b909a63afc37785010a9a22b444685a089a7364c76285bb0b6e16e426b8ebb0d1a13d426988971132222c2d0c8bb1bc1135e6c98ec509ae1682302c60504e916862dd85b70b421474757827510ee21d445e888d1bc3167c260873b1d19221e6f0888689af17546c98ec50ba616ec2db850f1ad24ceca1a8eaf04ea21d44468881098639bc75a93471e9211a468d808909ae3852737c0e91a9a346c721c0f3198535360498cd5808e030a434c0930185068e26a886919aa364c2f78601034612346e58045164637146a68f2a9b8b16e428286ef1c860fc26a6c5ef008a380c78c85d5286a4df46c34b23808a3ba413a92a11225068e3008d930bde2c8c43292a104ea068a591cb2307d6142c6e541a38c02364c0d190051b65068e2f78d9325b618040d18dc51a9a3a5c0228e031cde34b274bd2df1b7e375c96a83ea9cdf16dc0228b23267a380c43580e91e3222f42858f249b8b16dc6e28f2b1a662c8c99e850b10d603a445e8f249a9b17bc30085d50b76353428e88dd10de219c404888b098603a47378e75a9664cba737cdfb19f516862dc8c22834717bc6c992db0c0216ec01f8e0307de21bc4358867101222f444584c301e639d46a685b71b7e3c64230850b0346168474b8e6f034e0bf46bd4e758b6e371479584610a16068c2d08e9d1cea069c17e8d809a9b14742dc8c230a16338a66ac86909aa364c2ea85ef19aa3534247803f25b6380c1f7886525424a9413a8f490c0236fc6d98db91b8a3d0e2b8851d09c1353666a84d51b2617bc6a68e03007218046544d4d89aa364c4348cd51e8617542e985ef0b7616dc3008dbf163e36e424092db1b8a35346d9827510ea4a84440886508d2000c1f74d4d8b7250d428e8d4d0a22308a96dc5b90a0a1bbc1f58e439c8615327a1c60119f53cde27c8f3699ab21a426a8d9325b6401424085ef008a380c2e993790cb233549b680c503a23d0c022937d8a220fc41fe886ea6db17bc0228e030baa174c6968d2715b215c401384e699ab19fc2f780451c0617542dd80e9098e2224449888b25422024433827507e214142888f370bde011470185d31bf64db458f8cd4a6f3401424087650bde011470185d526da4de46968d150ae24cec6f98cf51a0a14441498f4aa6f317bc0228e030ba62c7c97685a7261a33540238dfb275a35ea9b6c0451c06349c77c8ccf1bf6201c43683f126cf14449a6cefb1ae94d062db85a718614b6e2f78d93008a123c1f7933d25b621bc079867f1012118465eccbd266b1d9432c4f498b7616dc9b3486990d213527a1cd75163e35ea79bcd2d19ea3484a1a8d329deb1a3c16948699b2617bc2db8ce91dea3cf4246850b11ba21a443580e901e622f469f8f258b423c360c980c49deb17bc6c980391c063c7c2ea8ed1267636342888e069da316ec2db85711e12120446e886510ce4a9444584690986130404080e90cfe34fc06285a70cb1381e2db8c4e9c0713e41f892d51baf16dc2dc868d09a521a62dd84c310d20faa6c9cd93087210dc6744d939d9611146614d478c7238522a7c68d0b6e16e426d81010212529c6b444d5a66a381c7018d930b6e16e42a78ed10086123c24684811a8e3d0c786864101262c7c792810909f6135444d886b07e217ec6eb8049155a33be16280c28a9f4dfc6778f491c06364c9a68f250a9e3cdc22493411dea21ec2ff805d0f9e4a8c0258d4701e64afa2a7c5b902c613c42a79357112a22a29a6c5ff269a49c46a3534d9c0e12142488f0d1e86190456c934580324a8a741c64115b1381e6778e071d06380c6c98161268a3b4499a936d11261f3c9a68078a6df023404992a69c0f381c677936da68a3b4499a85bb09864d36079934c9c0f4db41328e06a6db4cd47a48889254209d477a88930f9e380c6c98cef006a4d14768805b00ea01dc07981631a8e3cdc2249388a6bf01d43e7889284eb16ec2dc8274a68b380c6c98043266a4d7c9a28e8310de20247a482671bae37ec67753459c06364c02193351e9217cc1f7886f10121cf46eb934519dd4d9e0408468a6bf0fbc2f98f48a6af16dc2dc810909a94d369dd8d46a68316e42248cef28823bd299ad33519dd380e7018df71da1380e7018dd719de4cd49a6933d01d203cc9a08d46a6a3073c986533d8b764cf29a6c4811e1a123c2468d4728863d0a99ecb2310d2130a96dc5bb25b5380e67793350b764cf47018d47091e4d32701d33d266a16ec701934d8986222c433819b1e91380e026848d09023d0c7018f0ca67b03a40798d4704ce4cf47a48e8303364d1601582611c0d4d0699a9005267b123406281d11e854cd62228f4882f7204c043828302f61ec234ac69505a94c9637b84470c594c762798290a57f00cc03a402b8c22016c432802b251e4f720cec66f257e2072008c31d047a00443ff85cb0339189642187c111a218442f886f102c201cc312834f01d219fc1e382c6a61737946004e859d0a509495353078d761b0429f530187861b6c3cb4df3813a37ca97ac06f25e94bfe36c870ea5f3007401480c29b3302ac6cc52f58c3a107a973c6e10a654b8e351869f0f2d)))) (q (q (ReplayFast.packedGroup 6 0x1e9439d875308ce1a2c34392e30a9a3be2233c6570d0e196c32b87a5191617c42da879708ce3be47018039199d119e2dd83e50c46119c294851f0dc2112c4be85ec8c470f942dc84a50c3214a44cd85ec88d317c42da83e30c82291c97786570cb619bc3d28623003a00c402480471c06067c93b88a908d22c7c9718dcb0bda186459144698b7235ec2888c4a87d716d46938c731a72190432b865b0f4a1cec3b287531a2a11a41f5887f11271a1c3cb487f8d161a7c696854d89f2375c35b889d11cd11a63d28c730b6a16e433687970c321b8423384ab012e2b6469684f91895119e2dd85b918810fae1f1933f0bda3414014823304722b6467d8d0b1a5a01141498f9c8007068c26a85bb0b722cd42a6800309861304074867f0cae389c31785e30c82119c06283eb014e2b3c56993b915ad119e2db8ddf18610fae2f892db0b7616dc693846710fe4a94439886504ea4b2c79b83ea800717c496d85bb0b6e222444592a1254a219c13a83ef11ba4b2c1f58031000600fc28584f908d2154432b859f1932188e0498cee8b3f349c781934d1df115462f186411df23b5c77f94351ae9153626a85f125b6068c2dd85b70cb6196431785e30c8219fc260888911164a84952886704ea119c96583eb1dae3bfc6ba84f9286a3be215fc8630aa2188c68d8c87034613542db85b50b7222b4444888f25424a9444a88bd04ea3abc1f0854d1b5a08cc66180f3057e12142488eb51d8a190432b865b0d0e1a243a987970c3222ac2f642bf8466321c2da85b9166a3d2475a86410cae196c2cf8e89052e38546f992b51152067415f89f88b3f1cec2db83070eca35a4762850f0b3d153645688931012153426a48ad8346390c2dd84c7098619fc24286570c823ad2455c68b27424b8c71a8ebb021e136a2a6c5f10a99188e64381a30b6a188c32b865b0f4a22ac456866f058a4be445883e3148e2d1c9719381089d22c66ef8877094922b62dd85b725de377c62148ab8cfe16ec06280e9098e222444992a510120afc9f48e1508de3ad49868049198637ec6d6446f8b7616dc044863908dd188e64385bb0b6e16d431785db0c7e18f432086431d6a3854044846f10fe21cc44582751d5e188c0628e9f01d2131c261867f0906196476280fb0eb6115495387970a46108a311c8771d6a377c31148778b7616dc2dc8c5d081a310a311c5bb0cb219fc26084c7090603a476281d51d124fdc311840d167631241c78bc48c4716e45e68b45071e319a2a8c8630346154411988771a36012464385bb0b6e16d42dc8981182e30245948c15115218fc31e86410c8612a49538e150c46036c0469275017d22a632b865b0cde1e9439587970dba38e243bc1a30b6e2ca460b8c01090a02c42488eb515a23b1432085a70cb515464318dad198637ec6d6803709aa17c42dc87ff100e200495087cd11a209d475785511d7e21dc75d851d17fe258c6f5861100b6189c25e807490ef201c3e687ff112a16dc2dc868d1bae136c27a84fd001a3b146b4807501e6447c68d45519002234440388b109aa17c42dc86ef0aa218a40b486111cc209946f548638346109421b844507ee330a0d1c5ff03451816798844319d117be445887e8b471ea436c870c8a9f008409b44d78c0a37ea269c5b919bd0cb624f8ebc834713540d1832d0a9e364c2ea86011d9636b426b8d1b090a3ad42d18e8908c21ffc40392a1116209d42698eaf1d7e3d0c75d8e430c0236b47658e8908c21ffc44a88070fc6201446688911b2617bc2dd84c70cfe512c2db85b90d1a136c3a586b3021e35a43788e3505d639822d1cd930c0236b426b8d1b0bde1d9432c854d0cfe16ec40388911c86131a26bccc30c0236b47658d930ba617bc2dd85b71bf61ffc40092a5112a234426b8eb50b4612f431385c70c2211bc6f5808910c638522d1cecb0c0236b46fd87ff254a174c2f785bb0b6e2b0c4388deb0016218c6a3846e8a9f0cb40d184d51b26174c2f786011b5a153c74488771a36168c59a93410526031470a80e910c6330c5618dea90ef153c74486011b5a3b2c6c985bb08c2201c4488e430985168e3008dad1d96174c2f78b350526196470a867f27d2218c14f8deb19ee330a2a7c6011b5a364c2f785bb0b721d942d1854f1a3607545988b25165a4ef432c454f8eca16ec2a688071122153a2d1c7650c0236b46c985bb0b463ad432c867f0982222444a84d71a360a5470a86b9a56a0af40ce44d78ba6135a2d1c7651b26174c2dd85b70b463d2423384691a3618e403e8e15051a075415f86588b471d942dd887f1116153e74684c08a9b00f496844d7963e153c75d44d38b721bbc2a6850909de35a45bd8eba865b068c76581a31d8a13546c985ef09a612442418d1b1d6a18046d684d71d7e0cb4757827510f64a843e788cf198600dc02e8075097a5222196c6011b5a364c2ea85ef198600dc43b832d1cc21bc49c382430b9250c2196c5d510ee18046d685b71bf61ffc4038895117e0cb474487431bae168c75d81930d7121de27a850f1d7650d46b4432d8c0236b42e992ef093e291c64385ef0b6a16846b4850f26ae3aec2bd851d0d72064c0e4846502360844083806d02ae0cb471a46b98a3a1754485932e8b43011c9a844d783463b1426a84d31b2616e437785010a9a22a445688ab2542225444688bb11c6) (ReplayFast.packedGroup 6 0x167c3db86fd07c2068c2da87950ce6222c4bf88a8911705bc3c38d61004a130433785b3065e22123dbc5b918ce30543958587185a080425c92a70cde318a2cfc55702de1edc0d180250dfa0f842cf92a70e5e036c3f4c97f124e12ec4c2459f804a05bc2cf87b70f0e35846ed47b7834605bc01283e50aae147426e84a51e1619bc29f897f124e12fc4d1459f898232142bfc4a5094e1e1c9e644c18afe16043c393ce826f4d2c6cf40258b7616e462084d51016009462486af188e154c0b78003034630841fb87e8804b16ec405816f0006068c26a8ddf0e56308401285870982062c2dd8adf1506167c0958eb51ad2121409b80471a3500962dd84d50346000c0b7880b004a30846ef8adf0f6e2a0c2cf812b1d6a35a42428efb1a3515366438796804b16ec6ef8adf0e5616140fa85b90b76310429b8a83025615342a98c47004a0d041a48f7d17d522264ca8c0d132e1cbc3378888901716dc62785bb187a068c0b7887b101612941f089950e5d202e33781a302de21ec4058c0d1113315425c8c26901716ec2db8c3d132a313c4cb840d0e5e202c43fc4dd0a7d21ee2dc8c4a90e73ad42468f0290c712042418ec48fd33c242408eca8f6f05bc00181a32546012c69f84851e11167e24684f9091e1204288859e8e5f1294953851d082e080431185868dfb202c25246238e5e1ccc2f645ad8cde4a9a0b7c16f0006135479e85ad1d9612342858c268b5b000c0d185ad02de000c79e81a309aa124461392a30a1e013c6c645ada6ea34fa2a6c5bb0a9a30f2012c77503ce07c43b68024884f3bbc2138eca82bf1dd40f3876d06921bf40af8aa88aa3036c255454d9e7a142c28784079d9636341f5c04f07f505be00181a309aa0fac0b785711e3e106c77784250b7616e42278ce9098201746eb939f080d106e212844919d23b2c78f80390bee380a0b7c16f04e90fae0b785bb0b6e16e41f5841b185630fc60984b90976317c5a58a0e89a716ec2dc8c2d1882305425c84bb18c62d2c508441b8ae20fac0b781a307ee000c26a85b91e3e3bbc76584f9084e302a1f5c16f0b7230b40b783e30b7616e41f585750836310460a849d09a6153425c8c628a9b16e44cd81a30b6a15549678d8489a7000c64a441b8bb611c420d43eb82de16dc2dc8c13097212ec62f82c5141d05be00181a30c8205bc1f5847708fa006404b84d307f63b2a269c5b7081a4a6461885a9095631a425e832f14250fae0b7864109a60fac04dc09b08f9134e0b783e3034613542dd85b70b6a07dc0fc81fb133e310c26984d70956148c43b8417189e144427c8d7b038e16b4984855e89af1e3424e853489a705bc2dd85b7188607e428e84ab0cde31a461885ab097a088450943eb82de16ec2db8c4307d61474269820d0f2a12aa269c3eb0a4219042da8211012e2b62234c34725ae2e921f5c16f000613541f58e0682df1354001816f0ae20fac23481a30c8205bc1f383e30b6a309c4ca848f11520f046398aab010a31f463f8bc70fe20d846414469800619040b792ef08d2123c69f416f8ae2000c0d184d502de130476544c7803a00b409b44c1a6ee3c7c27e8d8c82df15c400181a302de154c260416f8b7630f429b8003034613540f381f10eda315c2af8425081a2a2408f93f1173a2dc44808d23068e093447b87e902de131c9388a071ba234fc2fc80f310e1131e2dc8ebb1d5e375c9cf920489830fdc76544698b7630821f5c4f91e3d09d62db85b918b9000e26a85f10346218c001827507d64a8c50393bb1bee00c467d8d3319ea3264377850902c61edc03b800d287d0fae0018df707d5119e31f86410afd0fae431800304ea0fac0d184d525464dfc23384690b721304261c40d189513062dd8c3c88d3121400c846901e613047058eff0a1235d2260c0a10b721034508930504422bac0588b4488d3336c2848ca088cf16e461685bb081a3082230c6410bd90fae13a81a3057f114c1fb4275834613541f592a3140e4dfc9dd8df70062112415f846909fa143c13a42bf9932348426b8cfa84eb4dfc22481a3254600646fb93bb140e13542dd8467057e32a46d980f304ea130c4468874857f068c2dd846104ea0afc6fd80f3100e224426144618b7621ec43a8809111a11846fd84c10a9a338a234c5b9194235bc0798d8e88cf11a4269848504ea21ec43a8809111a131c6c38d7b1d0635d21f5c1a309aa0fac95180190062012c0278051184e4dfc22484671bae11a413a887b10ea1f3c404888d09a6131c67a8a671941131e2dd8dfb1186338c64c80ab0532131c2a6c67f1979134e67d8dbf1b9612147418db888d33ba46908edd090a3a0c76b4467913e225c404887304ea0afc6fd8db287d7068c951804b00a2309c2488cfb193237ec3ff937f2542112413a8d20857f0fdc2248cc88007218c15f84d50be2068c001848f091a12041f584691e06119c32184d30aa2153474945518b761d940ea865901d219fc26344d38be22224447888b25422254457886704ea188c6eb84d307e2010c2a846238a0a144427c85508a9b38742f8854d1df24d9c2f88e1d0a9a3be4311887f1b8a0fc477f88652542139413a851d1dad21fe02280431b720bd46ba4623870a387471f92af06c22f1a2a6c4f91c06375c0228043113e36e46ba883505ea4a4c71f4467991617c42da86570cb6)) (q (ReplayFast.packedGroup 6 0x128c0b785350db21e1410685b500064b4c10083630b051fd660089f1097a30622cfc7850a52167a29ac0db041a081c2da87970a6a0f8420b840d00061fa436ec5fd0c4514d629a8579094919de21b900489bb17f436444d5889e157a251c78d02de081c251853500061a6c1f280db0cde19cc33b8003110a137426a8c0089bb19bc261853f134612f449344d5930a222a0b7c0030d561dd43b981e70eda05bc29b854d09aa1b7426e8553081a129c25583e308e2261453d8c350fea1a6c445c5dd0bd91fd608f9097172a16241a38e510df604ac4778adb11ae2d1c3a28c3689bb1b7426a854d02de000c2da84dd0a3a148c3fa92a718022614230888b190e4b4c0d1488b8b6a10dc78f8c9509e61e5c2ba8f3c8feb05bc2af84d50f0e05bc36e84dd0a3a12742608d6107c21fd4001487794fe2fda3fac985260e16ca26ec003094e12ac600846109b91b7626a854d02de1b742a9888b094e1fd425546dd8dba13540b788770abd222e00184d50dba05bc28e8523111612743af84c091171cac00185b50f2e1d7c101858290ef153420684a7253212ac43b89a3097a0cbc4934877800621dc26b869b034521de395800303fe14843af85828dbb135400186dd08e2202e2fe865a8feb11c41f180030cde347448846dda54e130c3378e3a89b7166c3fa8c5289ab135426d92a70dba129a394c60307f600742f646dd8ce6000c2db899f0bfa2aca26dc4d5000616dc1f184db081a267c255853f0bbb180c227454d8cee105c25544dd893a109e2138437085a3aba26dc16f09aa157c00185b7133e136c25584170345136e4cf83e30d8a14fa26ac16f00061aac3ba85b703ce07c43b6869b09aa1af42af44d58a6e154c2068a9118d64a6408f8c69174a0d1c6e986fb025623e45768861155211be5fa835708fd05be00185b70b7205bc26e86730cde19ec26a868b0d3a1a6c2a6840d093a305c6348a910972151c77f8f131c92043c26d8899110211bc7a48e25110634ca26ac78d1c1e000c26a85fd0a7d13760b780030b6e12ac2068461080e305a26ac5b7133d118630183f683470f8c2fe846082df000c2da81a3254e12ac1f18471081a105c26183f702de13542f684dd1d7e25fc2208eca89bb0fa44bf44d5a5a61a6c26a416f8956105c953847107c6000c2da84bf130a17b40b784d58d2e082429844bf87c61a6c4c285ec8347000c2fe8003097e1a6c3c68e0f0ce619dc0d185ec898717f400144bf8f1a202c2a641a3803a4a8c33793b11a3905be3118797254e1b7423885ec829f1dfc3be8d5a804b17742f0841710fd000e012800309aa21dc25f8729029e16e4261816f0e5200942dc888c82df1ca40b78025034616e41f284dd0e52053c2dc84c289bb312c26e899510fd21de0128729029e21dc445488d8a9a312a445c5b90986114a43bc4d50346009400193771e6214246c647298b76000c0128729187a135479885091bee36323dbc18b005d1ca60128455029d18161cc8b3a897f1edc798414f8b76053c6048025000618120a7c16f004a068c26a85b5029e0f9443b84dd097e25fc606853f10fe14a420b86230bda11c4953820d01b61e5c4f88729183212f460047298b6a1ca43d48c1d0d5e306a43fc53f094a12ac238820725ce17b225fc1a307ee12fa43bc02500063cc42dc8c150886000c6744407880e3afc21c8cda880f110c21a8cc2829f16e40a78003034613542038c4a8a2b07fc10385150b0d053e0b780250a9a053c3c6880b8f0e1274a108530829f05bc4058207254e11cc0a780250a9a10641f080030346135478f84071bae226c43583f70006135425f8ecb12fe17dc1f88031005d202e012854d082e0f840b781a30a621e1436e859f254e11c42f6801d07f612fc4bf459f8402127c2c3416f8b6e00940b785b918ba16ec621854d10ee305c61884b9097631a41628a128a9b14bc29682070f1a12aa2a2d391079512fe01280031e6210d4765416f8b3e16dc2dc8c5d097e14a40b78c17004a068c26a8c31097231a42a28c4f07d24cec1fb8ebf0a1235a22a2c5b71862305c2da86a30a8a313c1fb8c6b07d21ea42a645458b6e313c2da86af0a8a31b464787a525c51ede2828eca8b3f16dc2dc8c5d097e14a40b78c17004a000c3bf8c4f0b6e1c34798854518d512fe2db816f182e00945488c4f0a8e3b8c2178cda82df16dc2dd8c4310ee00942dc8c5d186205bc63484bd1426036c255878d19e6152c299416f90ee16ec2db8c430cde4a64252809702bf190423e4025800613542dd85b70b7214dc0b7880b004a3174621859f0a3a129478584a70efe19bc50981f918d212fc60b8553152231ac357815f18da2fd41d6835707a9167e0b785bb0b6e009462185b918ba202c00181a309aa134c43b84079e3e13e427e840689a71294253878d0837081c29a402582de000c26a802509a6167c20d84a5094e1e1c10085868b3f00940b787b7094a05bc01287b71e160f940d1866f0b3e137429f89a3124e12f44c2459f8b72167c63147b789a61094405800309aa11247658ce90bee142c7688f3c8b3f16e47858a11097a30b2269c02502de167c3db866f07ca068c44584d31a3a21fa445cc850b3d1ede2dc92a7094a036c28e8a11182a12ec616459f8b3e00940b781a30f6e1bf41f0888b254e1cbc10089a70e56161a445c02502de) (q (ReplayFast.packedGroup 6 0x5be012816f08c2000a08fc0250b762a0c01285bb023e302409b8adf098630f4213812b07f6013c6b7842f1941047e01285bb026e2b7c2dc8c4100061aac3ba81e703e21db4203869b0d2e047c2968c3d17362a0c2a98c47068e0fa2203c0250b7604dc56f84c300060c9422943e9825615246e943e386820d1c1a18c4717d61b643d58714864b16e42dd8c410d561dd40f381f10eda14dc2a98c3d0d92311c541812b1ba60d041a3834917362fac37292d71d520eb417c8bc51ac60e3459d4137804a16ec1f18137080e1154604413787c616ec01285b718860c946108c3d0b4e130c4c7898d0b6a106c9398c09188a0fa4643865b0bc61ccc09b441b8a6e16ec01285b718860c942d38c490b12130c2dc8c4100061aac3ba87730eda154c62384e915061d1448288f10df60f961a0834725ae2e6a1f1c0250b7616dc62183250b4e130c2dc8c4100061184951801907c6154c36485e30d321a6c23d8d6087c7130c01285bb0b6e310c19292a30032000c23085a71892263c4c685b918820f8c3118e0b1ac21a6c36485ed25821b645f5841b0c86285c1f28bc488370bfc465865887c716ec2dc8c410826114a192c325098649c4001832526e616ec01285b71886130c2bb8187131e263413a85db08350c9600180250b7616dc6218577030e130c4c7898d0b7231042da8325184209d42ed86e1082e077494281fb044228246f284bd232231142a9934b07c636f4364441b83be105e3b0865a87cb000c355877303ce1db41c5844a864b16ec01280030b6e310c2bb8187098616ec012898f131a16dc62180031842218c13a85db25de21ca13ac623034616120b7c5bb1b263022012c0030bfa0c940b7877d082e383c0a7827507ca1dfc012841b1a3a17b423892a701b611a644287f4883705bc1f283e30005105e26185b91336267413a83e502de1dfc0018c2d07c6318c25e84b91422305406d941e87c71ea43d286c8864b000c0b7870507ca0c943d284dc864b000c0b7870507ca0c943ac84c30d910c9613a816f00064f4c2fe875728a909d619283410b6e16e462e8275082e2e9496b86a7258909d60b78275064a0f8c6ee44178b6e05bc13a83250dd20f94001834517ea1e9c26e43e38b6e16e462e83410efe1df420683e315221a9c234432584ea1ba41f2816f00061aac3ba85b703ce1db42dc8c5d064a305c206814f0a6e1bec2ee88f90d9221841e787a717e90c9613a841711ea23640b780030d561ddc3b985b703e21db41928f7318d10c963d287ad18da0c945fa441780061aac3ba876d0df6110437c43258ef623b4477883711ae1d1c1c2839707162bb45e792791c6e0b241928ba484eb05bc13a877f000616dc63587050f524acc6348c17097230c21f2c16f0006178c3ab868908dd0f8e20d84aa82df000c0b784a307c6175434d869707ca134c2068e070a2a222429843e582de16dc627847300060f8c34d85eb0bd2105c251816f184e0f943ca866f0942135c62a81f702a612f450580ff027a0cbc2d943e58d2e1a742da92d303c20f0c004944518fa31fc5e38b9d06c20c7464182ff19010f8e251816f09820f8c1f28995098614fc39784710bda1b8429a854c87cb128c0b7800307ca180c25f93b118190f9625184c107c605bc2da89950afd0f8e1f283e307c21bf22bfc53f004a21fc31185ed08e24a9c106859f0f2d13060b78e06882f05bc2db8417189d12fe0018603080d105e251816f000612fc260857f07ca1a6c20684170a3a265460686530dba4f42329c0030ce61ca420344bf894605bc00185b5097e083425092d30a6a1b844ca8890897f11c425180030a9a12fc34c872b112217362ec865a897f16d400184a3097e15340b78995034512fe34d858303fe080c26b92d2894705bc43d446f8bfa194a1e5c6230bda11c42c2416f87961ba40b780030b6e16e462e846f094612fc57584dd0aef1a6434d8a80897f16e463385b50b36324470c866f25a61372251c46f07961ba400183630bc6202a237c16f07961ba400184a30ebe16dc2dc8c5d0e56266c4ce85b508de11c461684bf15d6166475185cd257250440fa8bcd07122fcc1ea8a8f0aee1564182812b1b0117362dc93a916ee361a25fc72b0bfa061c5a3869b275217b429f81db03f207ec5b584aa89471d84001446f9abe1a6c26043cb82de16e41e58a8e88971d1c484886107990f2e0b785cd000616e42258aeb133626742db8c5d0d561dcc2da81ed03ce1db436286c30d7a4b04633853f17e611bc1e581e1179a1d1c47f8909109221841b488eb05920d041a18ba326020ce412e862287971b6c5d18c2d0686165c3a483ca88df16e463383951689112e2dc86ab0ee607b40f3876d0d86319c26d8399168905be0b7820701b6112c23785b7142631ac25f84a3182d12fe36c8553122911be22585b708de1524548446f8b6e112c25f8c17081a000c35587750b6e079c0f8876d15221fa45d283471ba604ac42e846f15d91fa608f86a706a24b5a25fc44b02de16dc06d8a13094712ec618444b82de08342da800309464b4c06d85350b3e12941f1888b0a3e112c3f484c310fd112e0b784a30a6a222c28f859f094a15c423886e10db208342da800325a6223425f860308952236446888f1123068c001488f934a1524497488d80063cac24684911d7e34cc30193749117) (ReplayFast.packedGroup 6 0xd941508e870616073c7678a9b0bf21a3c10c823f035a1ffc3f7882b0fa2042c16a4143859e36ac01e823d0ffe4a3c0a1800d06da100c0044143859e36ac01e8ee707860db44a2814286db09dc7198001059e36ac6438009076a0f14165831d1cbe0db474382fd05fe359c0cf8ecf00823b9c46187ff07ba101c1ed89411d665114709835b06ca0d9c15182a1125a257410e879f1995101e1678dab0287050c00443dd801208b41e283bf129a2bec12687b086db00041b0836c84ef00041678dab001208b41e083c3078a0efca2b80851d7200f41ee84071ace0bac17892bd05f2397c743868b0bc63b3c14585f9047a384c3ff8805119a106c213827715f5109e1c583450d65106e1e183bf16020e2c3598d971459101e1e183c128ae3ae41ee82cf1b56021401e8ee7001204240a1cde9198100061678dab001208b41e083c3078a00040a18d67033e0104773800515f22524126823d0ffe1ec408381091c66515c75c414380020f0420083bf161a050c1a18a2e8287000400483c50782100457c824d080e3b9c11682cf1b5600f44a4823d0ffe1ec40a183bf161a049472f835b060a3b245178b171d9e08743cf86ef2599101e1e08001080200241678dab0f161e0c68c80851c660c7472f808b198200dc17e8e870b8a3ae41828efb1d9e3b0c3b38743163110060048401000a3a1c0428e33063a101a000c2cf07820f0c57f8005010a067c0008e32800b0b3c6d580a128a65252000c00507860f0457f84011d0e0b3c6d5800906160b44767882d1576203400084038ade094a002c3c307822bfc2008e8708060014719440785fa397a201c3c10786515c1788eb90212359a002c2cf1b5600140838d6706163b3c2fc8b691de910061678dab05260db6a298e12859f00242008e3304ce3b246608e5f0c22016c18e8253101e20c416782d105a6041c3478d67061a3b3a167c36d1556384c0048ec90c22100471982671cbe0c74660805b04a6203c41882cf06c23a1c18480cf1d9d0db60048ec90c22100471982671cbe0c74660805b04a620441b6822d07863464a458ee708060b3c3df83db128a3acc13694451c250b3e0048ec9080238cc1338e5f19820b3c0838d67061a3b3c37885f1088a031a201cd191dce522c0048ec90c22100471982671cbe0c74660805b04a6204411683c10f060f0c3c889670f7e041c6b3830d1d9e1c3c3788b7e880310041338e5e86db099c00483c3078a0efc72f836d080238cc18e8b5915ee0e1c74383071982397c1e183c51ace0584520440180120f041e19457010a0bdc17a8eb91dce3b3c6b383dd021213f401d8cc107cb08b402d816128450db672f83c107860f141df8b5716be0d0c52141ed878e28f20b7c21d043e26e2063c611063a18a4467928f1056094c00682d4814b339405280c71b9a001c01a81ed02de017c065836d01d609841338f051c0239ec1ed822d02c201dc3e2928f0f620944044829f27d238a2052c0c71b9a001c01a81ed02de0db410781fd1a7603fc079826700ea39ec3e287cb02c224644d587e1123604b405287b083cf014493240c780be031c0f38ce5063e17d42e0844507ca159c1f4c4b7097a30820f3c1e701d63c1406385c1092e2cea1f2c0c70196189c46a8809176233920f3cce503ce37fc78243e381e603b20f8d3c911b9079e0f38f450bf234ec04083db03da00f4063822b24f61ffc3d8816f0025079e0f381ed8b7e170402d805d0805079e69d81e71bfe121478241e79a76079c7828a211c5201fc7ba8f1b07ba07b40b7810f03e236220f3cd3b07b602040f6816f03cd07c617c8e4c83db00f4063822b0f721f5497241e7802634ea063c0c71e0a079c0f88ec6818f031c5108e2903da1fb20f3c1e706db017c2228ce483cf031c7ba8f1b07ba08ac9dd8d3b007a0a5414c8e291d4a28843218a4f1e0a19fc02f9145002602042fa80cb0c4e05bc46783e90f61031e0638e29052a34ec71485bd148e3c1431c83db1e8a079c2fc822b19ca00dc1f241f18902401421c8ce4818f3d145108f0503e2031c1f18d3b0102190c020816f03ce17e411592d914423c141ed882b0f620db44798e0107d3016c672436d86be0db416b8e4c87c73d14063816f03e2288478283db03ce17e404883e91c9a101c1f18400880f01042fc92d887d302440208a211e0a0f6c0f385f904560db4147862f07cb24341f1c0cb00bd0c962fc94af1c81031e0f88d89002634ec0488047039e031a0f8cf450bf21e241028ea5053234ec04893e90c86386c147829f1c020dfc5318f1b00be032c0f88325119239ec378929d270d0c96212843727123b1a0f8c1e70bf205bc02084fd25a2119440283990f7907b6149898282df0424083816e83cf1a3c346816f9c9a298c78d4137821213f434684d8823f17fca2a402591662282001c1f100061af42dd8025187a05bc2dc8c4103e2154c36c811f082604dc56f84c3131e263400186ab0ee616d40f681e70eda17b4541812b064a31dc1f18c490c7a4c221f1c60509b50c965418c3d15be1aac361830518921c5426d87ab072e2faa0f8c5b90b760094620816f026e2b7c26180030eea079c0f8876d188e30f41f28325150616ec61e8c470b723104355877503ce07c43b6812b07d215241a083e31b022e6c17c92d687cb1aac34e8a8307ca0fa20c7c18f0f6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e402084fd25a220144668bd71e5d001605c80f5070a040479a80111c8e5164788800500020824106878303f6080c1e18791077e34c46fb8d7f03ae042401d81a50e961f743f088050ad6370c17494531ce61c44711884d052e01fc1ee41018022391c002800107820f0c34e812705c903d61c280111c8e00140008209041a07ec10183c3077e05ec07a8a4505f20bb408086c31a6235fc73981a5109a2aba07ac17b0e760e140028001041208343c181fb04060f0c3c883bf1bee35fc05c8d3103ae069455780f51ce61c44426417b82f60f041e183bf02fe2de41c78b0082ff0f041e1838b0c7505ee1e083c3077e2e2c5c083871615040652282f903ad03d60088e4728b23c4417682e905d63cd46e182631afd021e1338312802300140008011140e370a008c5b900223a6c07a8009045a323c10483c1041a0ed40fd820307860f141df836112922c3457c8aff05420a8c1908323063a0934739835b19b228bc7978b17006e0874121879f0ffe0f3c42d885f10ae1f9c0f988c502da021c0bd8197020a1c840bf40f5852616e2008c0111b8607ec1018209041a03d417e8e7306163cd42fc810128a6388c002800100120a5469881cf2712031421280e915863362080c7910f061c441e183bf03d903d60088dc3000a000405c8d310bfe514c711829501ea0f6c77e86410cb625443b284911e5103d605c8d310022370ca298e23052a01fc6bf8107008200246f48cd8817300149dd800080230024104820d03f6080c184830705f63cd46bf8e73020e0c74067882d00120f1466c86251e5d00160048209041a07ec10183d7000a514c7118011007e01fc05c8d7f01ea391c083810106120bec79a8e730a220f9466c410181ea391c05c8d7f00220284a298e23078207ec1018e9b03ae0a5c0d28a9c81eb02e46bf801101420014a298e2307ce08241e0820d0f0607ec10183c30f220efc17b945905d20bbc79a91851ce61c4474d81d715ce0a5c0d28d97143502e6008800528a6388c1838e9b052e0bd47238361001208241e0820d03f6080c1e183010b75004600294531c460f9c0048209078208343c181fb04060f0c3c880851c8e004474d836101720c341808e730e220c7467f8b7e81730014a298e2307ce021472380111d360d840048209078208340fd8203078635fc05c83031ce60c74524816119b102e61f380851c8e35fc08394531c46004474d83611e6a1a3c28882d71e5e3364626883280230f9c0428e47000a514c7118009041208340fd820306120c1c17d8f351afe39cc2888b5a800b0f9c002801101720c2c0cf40b99b860044a298e23052a17ec022927b100e21b43eb87ff254a001405c84891a4a519425a83ee81731d842fe827f1df900460028dc301ea391c02285fb1d36004405c85b9053249ec3ff882b102601fc1b082830b8a4c542e58f111dfa0b5c34d85710202139a008cdc301ea391c74d8005008a0f9c0048209041a07ec10183c51a62067c9f48e2306c20a4c00883051ce502e67948dc3000a01142fd878b04060a64249927b263a2b844038f111afe1f5ca1580b90b0a511471140059b8603d472380450bf6323c00483b51e6a1a3c12285dd1d360a642b587ff100a204c41588cd10a6001439d86b30b721a3c1b084c3264209f416b839f073a0c8419186330c6e0a8408681a11aa9001614c8291000a16e6a298e22800b17ec022856b100e21b42e68f29100a214c3eb87ff1056204c14c80f51c8e1a3c6478009076a01fc1b084c3264209f498a82d706420c8c319863705423bf408680050b72347a2eecf35008a17ec1e083bf28a6388c14a927b100e21b42e68f290eca17742888d6d1afd1776a298e23052a0a422e6c50b14ad09166e180450bf60f9c698819f048a3a6c3f885a11e523bf452d850b090e20ba122c3c527d2388c07a8e470d1e01142fd8293048a0d843ff88050b8a204c4668f11262a3bf43208a47163e16e4a438f2881eb516478885cd1e6a13e41f3808501ea0bc474d82990523123c14840f5a8b23c442e68f3509f20f9c04285fb041208343c181fb04060f0c3c883bf1afe042407a8e9b28a60b9c7118e730e220a540f645cda8b23c441f380850bf61aac17c8d7f28da13ec17980f51d3516ee57f831d1ce516e627c850b1e2215c479445b58b7e4e922cfd3a105c915fe0588b648aef1a34084944e8adf14ac211436f86de0b922b5c5f90ad514d662a8c3d096e282a298ca9514f612bc541452d8a5a143c281916a8a5b45bc28491668a2b1e6c0bc859516c90b8639882e089b7016c0a3c5f3087e051a26cc1871bbe169c0ed8d4d03b9134e14480951d61130e347836105a513063618712897f3b4c77b44a3a10246d414a916288e308749db410f821e1a52232c83511a9117637890748897117467c44279a82084220dc5e70b99101e201904b0902413a201c48f090a4782200d3c701690e6e1cd8b3907162c421cdc395070e2efa0f6c1ed16110db62fd85f523d10b6e2f98f2c859f00f493d8803016509de8f291fb09f6431a11fc237246908f636d833a82870b6c19b410ba756075a002c39f01660e6c3a0821f255900060858001059e0f0c1e280051a32067c55584011c2609b45ae410b80020b3c6d58c8700120ed41e183c5077e09dc719836d15ee2c040a18d19033e2aac0928e1306c2) (ReplayFast.packedGroup 6 0xc0f981591255085e0bc874f12e6029c20d802d02f20eb43a783b10052007405f8139032208fc06693e28273064411f80cd077a08e411a8237106a08a449b896f014e09b41538d05205a407c0f983210272200c4b44191843e085c49b4179883600b40bc821f042e25ec1d5893e82f3106c016877112ea06441d283a1134224fc0bc8961014e25ec01683851132217c3f98514913300b41c28233046a0f241a082688a2b06c42c785148ee3106c4b0877102ee24fc01683ab12f608fc06693e3015626223b8c23f019a0a9c001823f077a08e411a81f302722264401896c854f08fc136802d070a20a442782a70ee24e3244cc13f126120d601688351295106e39d841a912f10843b148918db21c42447d0f924de438a06ac26d01aa5032446c06d13150ea60c283a89117038c01748898126012c06188858bfe19043f8462d811e3aaa315c78d0efe1c3a1f0c62d0b8618aa13cc03504f10f7e30a8b6a804b00941f043b587be0ed213ac3df04e90f2e1ef83ca8c470f7c311418f87be063a085c3df021504f61ef813c91070f7c9d5488187be4ada43fc3df259d21ee1ef8e7690e70f7c632486387be3bc229fc3df0a7d035e1ef80d690bb0f7c974467587be19d2429c3df26c121361ef934a90930f7c984484387be4bc241bc3df251119761ef865c805f0f7c01745ed87be17b241ac3ad12c120ce21b8322901b00fc1f6480b8db2154c465469584061a52280c21f079d13be28084ee82ff01bc0bf47fd916a4c2a2e2c3530b8915be30c856e86df04741b742db8bf60b6a0a6c5f50e79050e0a68142850719cc14147f787be0a7c11f9358827708c409d47f5808a244a3dfc3c7109916de10a8c52898f10cc6c742cb8b3240da0bec5091fb500b611f84c712b209b4069802d046e0b14493898525f202ac81840d38bb2179c32b402d847208dc20d934f12b200b41c38972805b25e4160802c81a3036c953402d898e1fd43df8387005a16dc0be821f047e03341de8239046a0b2c495895b0f3e0d241e7885f03e604fc0a0894304c62552016c4c70f7e0e1c3fa821f0836034c3d280d10bd608e4016823512ae42ac5a386ab0596256c9978dfd10ba202a3dfc7bf12f11fd63df84c712460e1c48f47bf8586034a38fc3cf0df6216a263c239046e106c9a7897281a7106c06893e701a50b2e20d823904661b0c1ad8310845325bc0bb893681a303444ac41e38152253a068c0d1047208dc20d934f047e09b44b940d181a22562069c23f053e0b1a068c239046e106c9a78973098e0b0449e838d098e08fc1628979122e268c5e1866303c6215c391871f10420a9c06980d1046e08cc8898239232608d48ba822923523e6c30885f5006e1fdc3fe87bf101a0b2c9ee44c78052007405f87f5127a08dc1c69031014e131c49147f5803a00a405f8239046e106c9a787f5206224f4053883181622492417c5d90bce1952416c2c5130d0d5611c823506aa194a407c8811a49202e131896a90070d4419b423f92ca0af44d182bb124e259411f84b713191fd63fa89330712251a3fac387072624d228ac9911276254c4bb8999014e145211fc0e50cf608fa012c02511f91fc616286568fdf0a547cd47778a461082263c239046617642f38357061e0b0c32a8605098d06460c887768e9f08e411b83a7269d1d363a787690e991fa61ef871b017a4eaa37dc6d1027e1f9c41c88f102da359437d812528111f4628e89628f7b0dfc1bd864b11051ee637f87050f2d18c60e8809301810ea61d481da8c4b461448186250c6113be28284ef247913ae28084ff09d649023dbc58f0b3631b23d6c219042e27a23bbc239046e1cdc1c145818b0e160439585b28eeb1c6c0eb4773843a4a54358476d8bee0fc21f0c6d307c11d663af865a8e971ea438746dda5fe155c38943df87be1b723a4c7a311bd1b7636e89808e8f210c40047458f0e1d9a309c0390c251d0690784f92445164e3c287668aff05e42c983930afd1cce82d848720b906be3cf8349035d13367d18ff287c3133428c43df87be0f84227472fa0da420427c908e8e531eb423f4721874a4f5237ec4f124791be627590de8dbb0f7c1f087628d8345048d0829520b11a669f58b988d2b08143cb46538db60ce2326c289246e1214835463b892a349231bc481200918ce015819a8c27318403b40658c260192318d0fd09f6497a312c5372209181611183af266117a67ab8f531e9d17760ff81f703b5173692d924309f249a22e5c66f0949171616c823c851b0af414645bb830204cc0ed45b98bfa195a2b5c75b0ea61e5a296c5730e7113a631e863f0f2d130e246849120d5039e76680e6896b1e8c38a44758a5a4272090c12125890f96283827c87bb1a6c273428381be0a0a1dac6bb0d8217b21cfd0e70a02438a1cec8d104f50cfe30c86d908450c8e247803f07dd0c2e9b586b68607020405b42fb89622faa17cc4e9061d0a8e01f82918be6184461242898902123c83b428388ea4a9a13ec5fb1149031e34780c684c71b9419f424d887e18c40cd4245881a15420d0c6112925065e02d8cac82ff187413292d704bd05ee6cc89d082034ca4314409d813a193414640f5a5c6139a05cd2a118f5004614480df1d0900160088e4728b23c44104820d03f6080c0808f350d1a001474d82ef05e20b9c6e18d7f1ce6)) (q (ReplayFast.packedGroup 6 0x1fdc15b451585560272033c06b00ce03c227dc20125ee4a0c33984aa877b00e424783bc89d317c494544d3895e2cea23cc5f726e111b6236847921ee142c86f447989e613d4873446d96a64402235c72d07461d9a228c09901e1109e1a8886287fb17e4a1683fd11d1001e003888c87bf001c1ef4179800e05e220dc0070f71039e00380e687ff001c27440f5800e03d21f4c0070ad50e9600384268743001c2694369800e167a18fc0071d990c2e00392e2859f001c9694279800e4c02120c0070e2d084600393a0841f001c9f7420b800e4fe2102c00710b9046e003811a83fb001c9d14149800e185a0a2c007109104b600392e08203001c95540f9800e1e5a078c007042103ae217849700ba4d7c26240cb800e223420f40a5920e1b22031c5c708d5017e9fd8c348057069414c82ce800f040401580070a3215b2003c78f00560d043c085190e22001c0a480a50b7e16f488b85a90b563ce45a181930bf2017c0318d8328360034906405f8e763a846fb8f151d82004e34680f8800f00ac1a080070f0216fc3c78013025a371a009c007195600ac10781fd0b82004c0b0805f150e4eec23c8db519fa03fc4da8dba80bf03c402f4013800e353c00381250026081467e402b800e03ac0158cfd028a004a015c101006e00ac02f80cb2672082c43e410181d604040a2c12502920514052410181d60402105c4250dd24e1a102c1490cd20292078cdaf0be610fc76f8dc11eea298c6ec81171b4103ae07593bb000e03c46688eb71b7610e42fd805f01960c2c6fd900510e2200425e946281e34eec02f80cb000e08146558daf007210e407884810be60fbc432886725424a3c95288d128a2001c6558c7b1a4a11b46ce8d3701220a7c40e4205840a120433b42058bea032c2e08cc5040a11146fd880111a20fa43134205800e33146d7830b088a21c2078c5f3086e12041858c748057083c0fe802b040a082c76080f1277603fa078c20504163b045a18cdd000e371c13c8d3508a203cc1208149014a170407889f51e72125c2fc8ac3167909e6102820b27763b02120c241277634d2120c5bd0b8212146528f0084172d0c66e80071b8e0f9c2fd844d07fe2cf4561900501e6082c69a4205800e371c66e8b43040a017a105c5bd0b82120412042058b82032c1858dfb0bea21c440080e911a2189c33f89a8805700ac1ad83a4825f00dc9c3402b841e082c3c085bf03fa08143c7802b084a21f47398715263d00ae0fe820b025e32e40038da5041e081413c83691ce60c7c731812500be00ac4e2431f950e4eec02f8e671a2203cc7f4427984f21f04400831e84f300dc28a947f135d04be0038da51972083c10585bf03fa08140978e730ab21ba401b805f0026032c6889387277610fc731412f8f0216fc3c78537025b1c5488b41178bee4622031c16907410056347831d183e4a7c5eb4007800e099c2df80150dd6156488b8d8307423ce466e803500be17c408b890f15163b9427e88b91e290056003878f04ce1e04387400780be099c00386eb00560524052801501e2398a00ac2670dd6001c0158279002a018c18580351eea058403b87c5251e2f2c18e812d05ee3912096c00702c20c2c01a80770f961f840a480a50b7a04240968193025d09e62df842503ce155c20d406384ce001c375802b140e3312015c01501963dd42df80430be600ac66b856909f6155c2ac842504f100ae2f98043019616fc185843f00c600ac2ac86e92646234c3e6886d00ee23ec0b084fb1ce100ae107820b03fa08147398f1500563ab22b4c0431972335c66e87df0fca15a2170c2e10bd914660a48ed5014909e637493c507e104060098c9a80c7017c223830b019616fc03182790cbe040228ac03728b90a3e013828e832b4a9444a8194899b059455f43a1841e082c0fe82050741106e760844719890ef607981f087574b2c0218a22874b16fc88b43a19ce633740b08d8286d3058c0b28cb8863f37ec02f42a786862e5210bc2c317c9052610b858903fa081418f8149054d0d5616287fc863f0c7c2de83551861052618f85890f121e042df85bd0b820ec43b38ea1194a37dc3618a7926723b0478a81491e010d5661b858d184d0c862f185d50cad0c7e6ff8483063e123475b431f89224eec694430b80b6017418f42a78762076a114c0172961085e2de821715c62b6c2c58aec842f16f45cf82cb184d078e266917520460a5488441918da614620bcc689112505de36286bd0bd90566021848707d904e60b0857681f317ec02284f90615033617282e7142d02fe0168385047e106c05f8929075a1d3c1d889231242247448f821902ee0334427885f25fa4e32066c0bf005a106c49483b1123a1d3c4908177075a248c10c8385047208cc3f980f9019a06b409291a481f308fc05f802d083624a41d6891f076224743a7892104da248c10c838506820f2442c881b0536033605f841b125200b448f83b11062247205fc41b047e03340168029003a05e41d6874f076202fc0c8813901f224cc49a893901564f8a07cc41b005a05e41d6874f076200a400e80bf0272064411f80cd070a17ac2ec85e70bc2085c4a3817701f220a4427885f242e0f243b4876b0f3e0da4154895f063a0d544a140f98e9e251c0bb802d075a0ec40c881e30fb61fcc11f80cd005a0e141de81ad01f2) (q (ReplayFast.packedGroup 6 0x2fb2495c491091a416a429c92b10a5237e27b88df2481246e99b858690fb246c4b98491209510c6218887c92f72a641a18baa854f0a9c53d497986862e724bbcb8f14e20d0c5ee411d823a03c206bc02d01ad25d634e837e92e7246c8f3496f8b32167462c496d9532299452c871d0a8925ae61b8adb1cb2309a2a2c79b0a890e2e62c8bc707162fb24a6c4c3210e123c92148fd94ca15045f948d9a62223649aa846c8237046c07a4853929a48e447e45b58ca21e9442988430b6909763d2824b001208d412e496992a24a12464c8c901f1256e4ad8a3092b3256459049678f0a23224b2c87f11fe1d4407c4951817602f4017469592a22c820c3c1870d2925860a9813c92bb2ca44ae8a38906300b4418831892bf1974334495d8a822d124adca3f071628ba4accde316a1255e0998135005d1ce63cf879b16a91a561018695030a1ce24aacfc3088a48a24a9cf8708b23eea440c17907fe17f43a8865a8cdb1b8c30f466b91021b5c3a441778cd619b40bb862a829300240a4495196a228e45a78b3f1d162a9a4a7c5f10e2d253691c906c906304d4418494ba0320a5c88d494985320a4c81d413189ee04c24a3d1d922760a648294945a0b6450c14a91a2901b07fc04f8836880300fc200880c926b514c49a43a591060e923f4c02d0fd2076a4a1c38707262ae2497c701125d0de61bc811d05c925068ea8fa922663fa48ed493fa09244cc14a9196927b1944327868910fe20f43a881789277469c8308295228d112e225819e92733e8449c90390526405a49cc2970532446249bd1d920a60a5c8ce49238bfa248a49acda71a260a547084933804e382a498c485243923be38d88ee925f0ffc0bb492b8922120c2469068925330c4613858f15b5249e0ce881d124b007c2114923859e1b22490c7f70ab1247e2098558923b156422a48c38dc2230a48dc48d091e415226fc4df257124662468e78922f466482582952269244e2fa871692232444222843923d124467d584371f6d0e0e1d982d907051326191848f099124362fa890c8203040470f490d806e3522262c485098904e601a81388bdf10e457a44c5892e13142f78d248e6f03f433480070add0ba631c82e8871b0ecc173873685d3022424b929b08bd098e1c6890d156a0e3c56641558dca055419e82e904c524361c3839515810e6e1cd8baf071e2fa21c6c39307320e345db425d84ba2412456c8ad17c20e3c5d648ad872a0e1c5dd4345915a29cc525834514bd24261678211062d241632786511086238a481c7550c7e196a0abc6d902ad22b65c1834306922e422deca7d0b7a293453045bd8b7a2f9a0b2c1651159240604c8ca2875714441d547b791a60e0a398c89f220118b6a0287b7189d109e023862c87431b94213412182424b5a096c3c101f204b4398437386e60e8247fc87f0e1923f6240907891374d9438786db04bd04f605d813c86eb192c1ba47378e6e341a39cc3ff0e7106360e4889a83130bbc1c1818d031221ca107c01f041d23e66a892d712c50dd61ba828a91ef0c2c99748f587620312478c5230ab123be11081d891db357c27048eb8c9e1e94328875511c71b8c07c442b8f0a0dc419d442991c610a421f842a91d31b6c1a9874891cf1e8c13c48e3a0ce41bc2198f5891bf143423648d988da144498848d38c7e1cc639885ec919316d437085ec918b4b1c2af48c38826187a45fcd5901ea189245dc04918a121f65c4887d17f122e62ff8e94916b499c21b84451f9d22ce1da862a82cb4c6c7a681651eb922c618588af82364cba456d31b1ea922ae82986ef20ad16f62de8347170922a6454850d0a1e47aa454d1e70a224822452c50b21912286288850f2485227e28385090a06492a371c6e30dbe17b2333c66713712276291935c913752cc0618157063d192632480f891331c0438380f891271b9c07c47718c8617b2107c02702ad07168a8909d0a1a459a0dcc20f038a06e43b8437386e603c2446c7550eba03e2385c7030e1603e243ec34714c91f760b487dc90c70cbc71d485d800232ec21f8ea6909f02141b447278cb61c9c2f64849909e21247e3484f909210bc90a4849885a11147de483d90fe1c3a41ac0b101562702418c13301ad031e37885f1018d20a63b387850c3e210a401c3ff07d2196a3fbc44f0a4a115239ac6e707d10b861c0873505c11f963008b488fc3515ca2f83128e231c4483147df992647523eec16121ad1f6e125800904220cc41ff85ec8fa3023c70447cb8a3a1f062c085aa850b0a14170c02d04920b823dcc2010f2f07e40ed478f8f0a1dec38745278a4e0cd40ab41e1848207842d447898f120e541c98ae88f132fc41cc8ac68f0310cc6a4477182ae03c23acc5fd0eb11dae288827c8b7f16fc433414590fe05123b4c757059d1d3e02580c28e9b17cc612473d8be620f4191471780b61844a4b47118de24192375c31f01851b4e0a4825e8cef232c38985fd10fd19ce80d86f1203919a607e80fb01e1185e4e789cb068a27622f5c5f90e79179e32e852e8bc3190c6d44303807a0c0a2ecc4b318e115f62598ade832b15f434a41318212069c01d81950fba04c22e0d00b227a069c84945bf91a20f822dec34306922e5a2cfc2490cb50e8e1d1809d142d03fe06b80fe8aef285c353456d81e63f222b5c4490fa115a62cd874c8a33) (ReplayFast.packedGroup 6 0xa22362c8bb148231420b2c8f500f61af436282c3058a02fc33587a9087a1fb444089fb0cb61bfc0d18643147e11541348919061a059453588a91e411fb647a807b0d8a0b0c16280bf0cd61ea421e87ed1102196c06294b30f0a1b6437f864328fa28fc22a93f71ac224642d48c01115a3daa4bdc97b17f5247e48f8a3891eb01ec16280bf0cd61ea421e867f0fda23d437f8880870f2d445fd838717a9257617b8268923f2c841a18b0692332c0c51948a994ea0e5452f48a5a3b6474c7d4843f14350a26107831e811b22a485f88a5219901ee21e808d00f60b0c144891916550a2616182690c021a24343807b011a10f416280bf123e10c41e185610aba28fc5ec84c312ba02ac83590870512200c32086e292cf3b845ee495d93ca27cc1a489b0923f02341348687058a0124061936f0ff91efe05387bf155e28741a38aca923307b42b0855d147d023e6088a6d06922f6a03dc269011a10f433f86870d12180448c891f0aba244416280bf011e01ec43e8407100619044b3491f92224794829848f14792466134808d087a0b1433f804910d2157c47ac9111f6645f48f2920312fe2572047c2c50cfe023c4f6484f812e11f2406c911011d1f8619c83370dc6081c320880c811b0b0c0468a5508a90a8e208828310e50236134808d089e115434382a3080e19042cf807b109d0a8e0468425058a19fc4fe808f8fc2023c0798fab05463e4a427c559058a02fc20985b4811f3d548258039011e40823f0cfb701e6415a1cdc09701e1023e30890570e9a412a046c44f0d0e0b1404781d507360314134804911ea030c4fd801f011a4dbc21187f7123204721cdc2c50586023c4ee844f0d0e109433f82690c020124183839b1206030c0bc936f00da0c7a1cdc0090002294c73e408f889e11543448687058a02fc1cd80c529660af413493e90c020124061808f0fc2193c9d3884f123e0c345308a5c923f1d9c48f884294bb1da43a883df0d9d1f8616282690092030c9b7801f10d21804062844f08aa02fc4fd859f11fa108c2b085230fc20ffc48cc91900010e6e16186890d0e109433f824f057a286c9f4839b274e2cd452e917323323e644ae919e94bb29741c38bbc909f02840e8875f0ea60c4c471884e873709a4300839b13f623f2530c1fb03b529765b1826d175d296e0c483b2939f2a7c05489ce94af147c79f4a55886215842ac4a5382220a423f0c1d10b521f843118d6087370e6c59a4a1ba3b63ea48e9917b12bb00e414848fd858a02fc096878527ed1eee01c80451f0910f629b82c304d2286c54b871311961b644ae88fd06121b0c4fb843d072a1eea47ec8fd17b9286e29b8454871f286c534838f14a5293e9958626949b4a8c00d80f494870c2c27046658622199418c4a41808e0c6217dc2fb17c927de6978c0c81d703cc07549c3a3ca116489d4747a3a61164899434f869e1d1c9684937926e02c405589c2926f2b5405389f68af707440624287850e0ada0cac19501e1059649b81650af51f7671e8e27056d05960b287dd02c20a5c8594a2f867201b419b467b8cf628ba51fca3f1fd610dc7e74a3f888a10e49224a3da2fa480c82982a323c928be07282b6945b10e48024a23a73617b2510c5f51bf618446f74a1b872a0e1c52e454f81f20f7c3734113802e153a088c03900863db2060ce1f0c6a044c0888669018114e629c8a8887db0fb4437800d1cc922ae455905894274014923424d8c220932508c53f01a1223e2ca8a128f571b644654645844a1eac1ea457b9eba3f0c14b8f9e88f7191423d857b094203c237ec53f09491be65718bed07122f1a281d26f0dfa140c37c46fda4de1bf44474a0fa1c243c427990f889ff13fc1cf45d58bc617524b5c96b14f5278625e89e085f70bec4f449f59cda35f24f8c5f5138b184452a49c18cea0ada165c2cb15c526d62578c3c935f2e245fa8bf3004a2eca498c93120c5269e7fc848521a5269685890a521a20ba4869453d984e30b429e8a7a9347061c0eb41cd81620a6a0e0c1cd038203c24d0c4b910ed267e0c785868f131e2459f41bd8f221e0c386411d839206f407841198232047246fc9810cb1236646188428e2b1e443c1871488db2364236850f11bd26762fe83ff0ea219520cac1950235266e322847c8c931e8c38746458c8a19224cccd171529265e29f8550932b1e34068833e93230f0c36d83fe931f15fc621498d8f461d9a471c3c311c523fe3d188fe9317421c0d290f893130cbc1f4498793fa308425b8c3292cb13cc92f457d95a215f4577492f8f462592383c707125d17562ea8654930b515c18949838a7e12aa4c0c5fd0eae0ffc32b490d865e2232450cf330076405a39ec73d1142454c245900e9143121c24490188e7b404c8a6849322b9149e21b873c80d701ac29343bd88720ef209cc4fd0271042e016810a8a77087429d486388662432352c509114115be162886282b314340ac446b8f4e11aa1bcc6a506f101b6036856e8d9f194432782c5017e17b20a4c24b029107c601c81f08a7714ec36741af8a9206ba4bfd1e5090247da4b7c96f0b2e2bca44fc96f15c51416829848523ed13fe27f8504873f25fc44f839e87db010c51183ec92ff490c923850f21c11cc64bf90bf09e2478a282c5050e6125fe2768507218925f618a836f063125ce5fd8be50b2e)))) (q (q (ReplayFast.packedGroup 6 0x22d21a3c3470df51ebe3d2890485c308843f44285850a0b82283c2390fb5133628384cc84eb17f413a47378f221cda0f2c5d503ca1ebc449458d8b1a2b8a4a9c95320c911ae9ca846b1691254e8d582952295252e07989529293429c4fa8ac31d31246e208891a8a2f2d3428b89d6927725244a5893a94831d1471d4a3f9ffe423c27e9080947b41648ee8297234128e67bc8f869467147423685349107220c0ee425984b20ada514cc89040e4fd2511c2650cf60b1a3cbd27d23d504663cb8119143737dc22a426384c62f4a50ac80b10191e5e08c85591bee1e5a504c2991fae0a4c243903493db02a44ea41558c86177c9ca4119823217fc71e81548233046422a49e3a96603149d382e4851f0a3c07c496593da2cd208cc11906ae259440649e18eb61d4c05183e892cb2784163418194721bec583415582320d5c163826513c5046618c8a0708aa0c6450383190c02195c32c8119077e1e9c1ff88f1089d046618c831302aa091c30086570c820c84113880d0302259408c80e5058d25961e282c683af25941634181817e202a0aac6590632180471e93a71c4e0c4c190815505ca0604a5981d703be15640fd83e91403148c22741558ab209840aa439b8736083c0af49f384aa0b1a15ac2b51be10e6e04d839b02bd27b64eb84bd169925264a4893a8f2f1e5c22749e584aa15824f1c67b101913a637884e893c34a342ac44518efa11424eeca2905c926e62ff84549363234c1c044eb89d63f424d7cfb91f5613e47d849a3a1de121480149879ffa422c27e907e930b3f8c0308f5c92f741840798fc492cb4bec9ae82b692bb006c0278f648307422c80b832520fd027e0c1809e92b316cc2d483771ac1250e9fb8e5c8adb15b4832493d935e2fb2499d2a3029237e2405c80b0a7e4a9a278c4f10a124892174c48505d124a692a84852115249687c926909fa496a362c6fd10190b6e36282db22ae17c48aa41958a42147c0ca491b901612aa48cc18f05111a8630c86a091eb169c5234797881a203227dc4ab09f61e5a46cc87b111522ee953880c8913483c244921a874b04d41d248ad8ca62322454c643046e18746a888d311c5192e4b192c51aa10b2e32582ca914b14749ae480d901a261a44fc37b08d9222e10081f903ad071e0e38a3e90bb12dc5f5483593722a0c25b8a94901b278450484af1429202e06f888a8fdb12ac06f815e8e8b1dfc3a246a385d61aa22c9c77d0b25110e7c58ca48883138499789331abd10d68e58489208d071e221843508823f4a0ddc1c7037603c2296c7530d4614b23cdcf63090a3f823a4c31706ee1892015c07f01d200aa3a0c0f3194d1c760d2908c8d8b0b6c2fc85f52499194e3c388d889e7194c27986c48d8f2b9456a84af15b91af6185933689db493c35e443d887a13b2362d14f22ad1af691f84f52499194e8b792dd22a51736935924909f24982277c741245d13ae7c08fcd09ea3f52249c48b0926482a21ec4eb09de142c21e44ef89d6259492342cb859624a21bdca170d4e0dea276c5cd09de492c276926286f70df41bd86a3197d00965288a9114b20094547464b9252162c2cc8aec8b1b2bcc2c68aec8b7b227c613458785d60ddc23644f38a1613cc8b245778dde406a265caef138e12dc56f44518f0a1e343c888c88137190404d443d89ea48ea1bbc57728ad0dce1ef85ec867f451c84a81a720190a8e062813503861baa14ed03326a643d427c90e4851f192c1bb828f06d10a26311858684c7250c5d48ac4849b016c3088a4e83fb07f44ac42038dee42420fec1fd17f60e6456441fd872a0e4c57941db808600e47b74095812a11420e0c001200a020a0c8c1fd1445063600d8c8c831337c41b9417b80da2b3a0bbc5bd135a12ec1a241398de217c409c4165963a28d45518b39165e3a2c59b4123803623da051c5230a9d01f6141892480f71c642a2406d906a05ea034c07b0f5201a432986db12ba1c3a034c06900f650cc3c887490dd2000403686bd0e2a1e2c1e081fb04060efc16280bf02ee19fc134830905ee0c3403e859f0c82247c3d482c504c6268c0ed94b30b5237b46b0880b0a3a1d8c456407d801232ec42e8ea71c62016c1f08611063a334a036c3d7001208b4162867f196e39f4036805b007218442f9843f26464e1c38b88cf1b460bdc1868e2f1aba041c3d8807d0146343c02480c280db002465b824d1cf901a636282c3123e0b140b2807b0f521b14161828925fe09a438780bf049220f43208643127a1e3c21e82c5048e06341778249060e08ec36b86d5070a02fc0bb806911024a9c37e82a3082208040fc820714b606240ec8123054e1624265897b058a01b40b7879b27264c4c38e80ab13c501b64f48b8917e602ac0c886c7053901a63fe844f067e01b4153806910a607042d946c582ca01ec16280bf0f5219fc49e828925fe09a4123859f031a1904203880d13f9063606280c3003e0632144c30904d1059603d82c5017e05dc3d4866b0586059497f870f0f1e1b5414486c504d209242cf86430c821fb2440d2a70dfa038c21047ed8f521c3c36b86d50f1e4bfc16280bf0cd605dc15388530b6616a46bc88fd123626146b046c580f60b1405f866b0cfe09a42cf8641080e203445289d313ce0e5450042a7854e2f92144c0c529661b149fb866506d2012418980c30386) (ReplayFast.packedGroup 6 0xe1c04d81c508a90fee49c8b2881371c6c16280e901360b6c0e38a970f7a118c56880b116510e1e13380a3276a012c132832f06b60d4416280e90642372421281c505b6113c4f085590f6a2524122844310a6309a0e2c2c50e3617fc6178386813717fc1fd801b070d012e9da832f01460b9c1a882c5038a242c190935b05ca0aec9f483811876285c04d804b01a2115451341c5a76a0cbc05182e706ae0d6c1a882c50df61edc15d93e912160c84066935b05ca291c61d80d10096071422789e10b0e1b1c1c9867c8f6f028c9da832f05ce0d44162890b06424d6c17282bb27d20e0450b809b01a2289a3bacbdd07262b4237dd3b5065e028c173835b06a20b14485832126b60b9415d93e918760e0450b804b01360344416844f13c23dac2c38c2688eb11d41cf86fb200915fe4258b490afd185611087748437086c59a446388c640148c38ac31f9d118e8a8910d1a023e321e4c84b0bfe20bc5a487b681931854064421b89722d320e2c2c5068d028e0518267062e06be3b293b48147099c1ab835b06a221749da81c50146115418b85590a462432051c31707620e1416293bb0e3624342ff80a30e72103495c85310cfa0d1c16581af04362e9c25787a1131d07161ad81c526fe37240e38a97129a30020e2c267062e4ed41d88357161e0e9c1c2835b06820b1405093891b92071c54b879315a20f2442f87f308c630341cf81c50b32401242ec267062e0d5c1ad8341276a0ec41d3832f0aa22174227845327761c6c4308ca52572156428f890c90c32c3c1c282c50cfa0f2442f87f30a6214dc98183470cfa0b2c10d87a1035e2e9c2578df51cfe2f020d7cc35184e06bc56d485d865e1544416c2c5144d1f6e3c687da8f7b409c7ae8ac3202d163e5518b2f0b1e2cca3dac5591e2e157a3ccc521115d0f661ec805d0f69052e5c68a6f0296292a3bdc61104a51dc61f485ab0a3e160239cc5290c321a7c37347358c02389a0e9cc9d0c51035e0e980d703751cc619084050e6909de398827688430f7c210472f981e30145fe471f9fce31ba375d0c123ea13f48f646cd80de09a2351c7510eae153a336d1d723ba13e48e94653846a01bc01745bd9c2e32bc29f457f805a26c22bbc6011c7914067ca8fc91f52031c7d242f385e61eda277c02d10862632276c1551691134e4b182b70cf63baa259c5f71ed111063c2877b13390f3e90390cb034e415a1cac4b317350e2e5688bdd0afe305a10dc21b18650e1e32c83211c7a27720f2c5ff1c79028e05181e4868f2cd42698b4c83cb38ec42581e4843731bc5fb8b4d18d22bbc3ce857e82df05bc1a3821b13d10de630c8422868f05bc532429d818a072c37541c18ca2193c336853a8217110422140a3880a0c8471386e7111901ee03d80bf06ae0d441ad810b038217f43ab87510d7e0b1c22a844f078a19d4051837284fb103437e41c180f60d6c08c82fd02161d941d3835704ca11542279233146615620c3c5772039042e03d865881cf27a442e8bf680f701ec328844f08aa1a1c13382650cfe109405f80e7082616d428e85230ca61b3c0008bdf04fa1afc351829c81cf0d6c48e407b86b6520422a8537089e0af413382c30cfe0d04212835109ba0b6c073943505fa0bac2ac840d0fee148c17d83b702de01ec08584f309d61dc401b879925a20f3c400886111a222d40c380a1018a35340db87bd054607047b5828f872a0e1a0c3c7990d121a1c33f82130b7a13b40c3862703ba1b3430581fb00061de438c817884271cbc14c84ee821705bca4084dd0d121a1c2c481e10af64e5445a805f1f221e6449a83c912da05e442d83470e324e4c5d5407b82de19fc13e850100f61c7c15183951256309a03dc67f04fa1ce428081790e3e0e5403d40e7a90213741a884550a6e113c15e826704ca0b0c1a084250ab210343fb84150a3a148c073810b08da0606505882d184d042e1c2948109ba19fc2c481d524da0a7413e8bed02f205bc38c896e81cf520426e86890d0e19fc18b810b08da09f40bc83ff051e0de40c080e725de084c5f685010e3e0e547b58c268303077c58785bd18ae24ec3cc81808217520426e83170cfe16242d981e1272a0b9400d80272966382c936810b12b20a74109871917da14041c593928a031ce462d8a0d151a2e843cf834710b6140239cc21d043e26da38fc73916822c1438f8a36853b0b6c14e48b5964205bc45a4545872a151245acb21169e1ce40c0cb21079e060442d427d8012000413e8dcf116a020a1b9c3ff06e51dc616d84f309d600dc3b892d092e70b2c49d496f8a8a31620c6c18d1c3d25ae4ea89bd1396276c4ec8e6b13550a764fa829d138a429a482c63f01460ffa46cc30b0a9d173e2e78a1c917f052412f48b58c22149a2c8caf30b222bb22dec5bd12e625bc4b54893941620b62588c3c8c5b21fc3a5458d8c5a16323d7d22b244213f486b4771900223441f085cd89da173217cc2f90631025e04b89828e0b436c84a90b11ede3fe42fa83e28263489c910905f243204c486b46478f9a003403b446f9c3211bc38286ff07fd165e0278ed88b17162c2cb8c6c8a770f0c3d744ff8a6e13fa296c02d11b1140e29b8502881717e420544df869214ea0c5c18b09bd0a1e31f852c81bb037414342b58c8e0ad211bc2370ee11fa641680be8fb71df445f46fb89fe)) (q (ReplayFast.packedGroup 6 0x4bc3ff880710024a843e6886d11a2236c3138681040601e410c826d207e46c48bb832304ca05fc8d691a112c605a422491b6840737ec3ff92a1100e1f342fa80371002234446d844501d203cc25e807304ca080c83a900502fe41c42248962843337ec40387cd0ffe20ac2fa887100f2003402b82d1055220eca0141af888a03042fa804b04d64e541af8dfb025e1ffc403880110561f3446886270d020a9441288231072206c14d80f3257e01e4006940305a1032e4a984ed013a17fc90f86372425030622285f5018215b456140c1849611142fa807301d22b0a039c2c707a209a2025c073226206bc8bc91d10bea012c7d38037088a016c060904701e64afc1178e210e2e1f148e38295053219fc9479195238a34dc99a85ff053e11ac16340c1819642ec039913123a206bc8bc86111f4e11142fa80c1238a0a0433f862719ee235414f880917620a4c10c4281a3a23e9c0399131035e45e402d8281053e205c9479446850347447d380cb217601cc89881af088a03048e2804b058e4fa4134919506ba0a4c08c8b28819701cc89891d1035e45e47d3844500b617d4a3c86111bf61fac09787ff1002058c94788d127ba189c6b286d10d06301a027c5ff0cad012e8e8804b239210b40d7917901d201cc89885f50501012e8e882a1238e032c0278fa7088a012a150c0e9035e45e48e88073226217d421b828195863e9a065d1d1019611147d3404b80e644c485d81af22f247442fa8e551f4e016ca3c804b2381032e06591cd08920fe2065c0e9035e45e48e8861100e644c42fa8e551f4e00dc02d80750f9e235431481a10dd2032c8e0422f891e03cc2f74219a7d246520d7d1d104320aac8ca829f00e644c42fa8fa704ca470415c82bb04aa08bc82381af052a28143ff88011026234414085c7088a18a4374882c845f08647d3826523820aec11790bb00e60304188422f82c23c34117423d84ca0c5210ccfa70432411c8e88073226237ec40387cd10da09948e08311054208f40748fe9239205fc4b182e5084a47340b48078847b08f416342e580e644c48e885f502fe258c21284490fdd0a868e88073226237ec40088d1100e21b410c90470bea19fc99291cd01e63fa48e48445064605fc4b18449238d08f61d682c30cb10866039821904ca0c42119c6db0c9108be0399131008217d46fd920d100e00343e6844500ed08661328073062a03060e78e55018107561a9823c835f020403f91cb0a2a46520acc26705c90416133810384c20406503806880e701cc82381051f4e01cc823826702060c4c080804910d2472c0ac826122f2470431991d082b3121c2bd91ce82030984039904704ce040c18991c122f203f407d8fa723a2041472a8633091a04048e741039f4e01cc8238103020b4eec8e34103916e099c8e0816100e6411c05991cf0092041432c82c510d2040a082c8b704ce47040b08073208e02cc8e7804907624c34081d1cb020610fc8e84103890e143401a83ed02b102ce0d781d480e7099c8e0859f232a01cc14b91c5116e3e9c0b080f323a2111403c87cf10de281c8e3848f033501ce13391c1046602cc1308fa723a245e408188b7020a0b1c14f8d3710221f340798072820b0eb432c410384ce470430080a104663e9c8e8826122f2040c8e38df70625040e31992eb086902ce119859f232a099c8e08e571ca6098416082bb1f4e47448bc80b3062637dc8e3848f0c6502ce02d803301d201fc1178385116e0584039892d147628c451587c50f920a843d887d502060414059821916264cb2119c6170b3e028430082670466091c13087e08c2f0b0c162860104ce08cc30b8fa70c5a03cc32089d3090a472a30bc2c504ce470430b80f31f4d20b607986168b3f190c300859f057a195a2cfc82d238a190c4809395120e167a416c643070a20b40aa859e905b0af455647ef8646471a3dec293053246b49f490708f6f266c01380f489f713ec9774799858e1cbe15882688e4308cc163826113811bee3cc80f08d8f00b44b092848d4f1e343ca89810e8917a6163835d0c0909ce2fc827325a116164f68b2e8a6724e42f4452f8a6614bc3be87850b0a03d234cc13500a5080e4558203211517a60ef80a3154d179e3af89228b732a849938f1c82af09e40ab410183a204022c3c6410b7111d634c8b9288c72f9410e8a7a884f0b1443b43958bf217ec8f54387858a1bb41628999068629fc1ca8b8e85cb098403442399fca01847af421b89fe11d20eec5e914720a643f741c580ea4ca45e4414f86b6032e065804b058a0d4417e82eb0602152c38d82bb01ae4ed4190832f02aa37dc0e2814f03ba11544f0844e83bb37240ee414f9bee18d449d82cb0e564c0c95c87671c164cdc3da814f03bb2a5c49c41c5858a07147e58346838b0b140a940d784420774099813501ad054e10d8b288197012c065802d008e0b14213865906420cbc0e282210176074409993bb005e19a400381530aa2113c3b18559265e10f439741c59d22012a065c2fd0095028e05193fd1315028e86b905f034e489a04dc6570c822842025c2c506a20d6c051823905ce4ed4197804b0442185405e80bb038a06fc2d3809b0d4e10143988a472776179c0688455019507162dd872106420b9204dc0bb017a08e41ad81bf12be1562025c0a306b60d44133804b04ca) (q (ReplayFast.packedGroup 6 0x3fea1ddc4f51eed0ee67b383b9214213dc8b243b989ea143c84d43a5872625021cec6430cb2101471e8601074a1c6c1ce82690576386c479801f1ad6097a1d2c2bb27d10e761ce9453029d0abe228887f0ab90626321945303110556a2987690d3a0abc0aa439d8bfa38f21bfc93501060a5c6cd436b8bfe013c5084323a036447414b90f2863734345a64303983a1764624427f8bfe09fa0f8cc1b0f3e2f720bfc17d1249030621f85f303e1003e00790e702fe03043008f7f04c2099c88190ad219a18cc24086570c8243ba172c8f501890b5e31d92f48183428400790e705ae4014060800f21ce05fc246865923064402060cf7f05ca440a007cf7f02fe003c02790ee801f440c50390a1001e2ec440387d72776400c22b8302801f440c50390a101824eec801817f052a0a6485a90dd0c860aac6d4800e80c7020401980f300c633aa0d0c44703424ca40cb42e584ce099406090a083e331d400581f082ff05fc8018f7f22060c6c06090a104ce0b9218dc17f20060af48818f7f088a1a24343826104ca42842fa831b21d218746a88dfb100e21b46b88f7f0166440418a85070bfe439c24688dc8637440c7bf844502fe400c33f9489119e4a8463d8495092e0daa0bfc17f2142440c7bf8033058a19fc22280f3064642b402d861100ea1f143e7928f11aa094c1f0826705860c6c37489ad21990c8e1bf817fa2063dfc33f80c101e6218c874861d02fd0b5e21b910282ff440c0bf84451efd05fe16b80a104760a5414c90b521ba0aac88185e11efe05fc493800e85af17d46c88a05100e1f5c436832321ce0b5c181c0a121de268c18180f31efd0b5e2ff82350c82013c32d86870b6a0b5a1c7c31d0095094622285f5006e016c710838f1c59030601b8445215a18442fa823b00b60e7480180f30e2e388403a867f05321f149478251053e03021ced0ad073a4eec873439d888a401402d86110712094414f822f200611142fa848d22024fa405990b521ba0a4c3fc8e21071f200425e839c8713016c2fa8037088a204494787cd10da233c03a88dd097a09ea1bfc26121410daea3390ee86cf30742ce8ad086cb03cc680435d939e02a41c489cc867303cc4a74301a37a424414a917085af1e9416280bf26ba01bc310866f11c60af436942b7840207e40ec42a1a5ae141c2b04063a54a4a8402e849700c61022081c9630cf610742694067a6ba0ce2017c0670319001e01780070cba264c2974067836e074417a8307061a02fc300806710f60af41308a41056e4b0c48387e480cf011c43486012776019c0998301060e0c3405f82610e2601a415081190c0a175440589a880cf04cc0e181b7017e0b4c0238103005e019c9dd82d685430c049dd82a0866f054419b42d7800e4b0426a410383860b4c18f8a0700ce4b04490855e80cf0c040338103058d09263d4889a80cf06dc17a8307061a0c040238249017e070c169887b01e2197416b837f026600bc033835d0c564b0c15b435f86be1e5c904435f86be47f427c91e686bf49f427a91e286bb02fc16981b70386011c124887b01e219742ac434b871e256a16bc78f0ab1092605f887b012209243c382d68493024405f887b04920b5e13082b68493024400f81c305a606dc05f887b01e20bd4180830d0f1a1dfc159867108fe0ce41d282490a421aa439042d3a23e02849dd808500020b5c16980090696099ca1b80e906ba33847a08e4b1cf23cec21c80c686bb00241ae835f19da3d1c246863286bf00242fb850b06be32d46738437018d0d7e42a800886bb00247408cb71cfa142c26d434b85ae50dc004824b06960d4e17e826886970b4c3c587830ece4ed216bc2d70012092c172d3bb00d10b5e3c1879105a60b5c3868005058a4eec03d8a9685af0b149dd835b00f6157a169c30d05a50b569dd807a85a70c14a5142cd966a275c2588b3a856b129415a84a6854b0aac13442a180d20b1a140c26903ce01a2118c7a7046109c616285310cfa0d2411f409b858a026a11fc71f186908c611283d48433061c80b420f807a0a54a32404f8c82013a101c2710ff506be89a8af1233105c610e8f2281bb17b433a80dc812b083c04a41678e06156a0aec68d09a105363af8759290227ec31e812306c5045618c8311008e074408a41238bfa03bc20d410d8fda329207bc123254503be31f87268197144423c407782fe258a02bc14d02c21f1c03c400f9bf61ffc95088070f9a17d401b880111a2236c402884510561114001804b04320304065800f0c121724305860d00ae01d403b80e901e603dc07782c700e609946a19075078e41646a8815d06360d2c16982d50dea0d7c0869395255a0d9c81f4057801a015416a82d706360d7c12f939522ee0a54815400f888a086406080cb1bf61ffc95088070f9a17d401b880111a2236c436882b0006012c0978627035e1a0c3408203047e21c403c800f001a015c02c828107720d7c9ca823105aa1a2c3488693118e1de445188510a86059c14a8323236245dc392836b235a18740bf8b7302e24cd42ff83cb26b9059e40f83b920560a6c13283650d82059c3e94231877208c416694030da21fec41f87230ef10a0616882d70776500c368869327ad08661c28299052640fc9ca881d013a055404c907d079218dc3de41af888a030406581af088a17d401b804b1bf6) (ReplayFast.packedGroup 6 0x23cc04c85ed11a625d2090d0db219e10fc08bc48f2009042625b8d2481973dbc0cd886f1012076c12140b78002053a045c73d127611fc10a8732811324dc2c28aa6810b0f2c61340738de216fa028c1210ca500ae000875f08dd001623886b080030004002937e80131a3408486390111001600293bb000100162128009010a4bcc00294370cfe34f40158a2119f100ae0158000800b4bcca1b80090002092c0028269005701440454005810a03cc019800900b6109403a87c90faa1f14950800125e617fc33f80bf04121e44133802b000a114c039864104fe4a8c00c8e0b122a103c33383b5037901cea2980f30066002403989131e0e38ac242820e80e7514c07980330012373c6cd8db7067201fc2428dd5016e0bfc14b89348057514c0428425000200243ca820d089212ac039802b0e2e17d46d8845f1b6d022e9b18000810b00040428c9725e611240028ce7084a0f0c1df9453196250dc33f808b11aa20240638ca704ce1c542188cb6818f17d414a8a048117002413d83e10bea1bdc6538267196d021664b9453198e32c410687950956109400482e9199a01ce00085ff268a382a015ceed1a7a3c1c71580f3098900563d689bf0b9d00060398ce7018e022c042801500e600ac0008ca7193e08240fd83c503120bfc6588ced052a10dc8ff40c7810a0bf4015408b802a01cc0cf82d3192d021600a94a2810717cc9f2401580e600ac0008267196e0c1c64f800906120bbc6768cb50a220052039c07302b2020ca1b80a125e5020e015807302b250dc1338001010a020c69e8e4f1cfa0b4c1848d8b1e8e058408b408381d2099c004805b007210fc0e980750f8a1f3c947886f17960024184830701060e3c740408381961bc46ae4073800200ac0048073010a112c0cf82d31a7a3514684843f018e0bf468740738116002402d8001007200ac1258083087e01cc07480750f9e21bc13482fd05fe21c46a580cb1ba901ce000808b0056020c0a3800904960f140394147801210fc30880390cfe06a438b8627015623544048bb10e81020e23580088057051ca29802b0002002421c822f0106067c1698d3d1a26340c149825108b108be0008009045e09bc079848f0182373a015d45319ce051c0008bdf1976329c65882931c5a201c436802b05a6122464b402b828e329c65d94531962339c0458001033e327c01580090c2250dc33f852684df0284219837e828f000400483c107860efca29826702b250dc074814704de339c65d8cb7196217cc3088297010a325c65a82d3063a0d8464f8b791492041c21b834905a21194314426f8002099c0ac943701d2051ca2983d7001208b401c805b090e39f47068e5b087e238414b826f00ea021468787c51c5e0b4c76d87b0890f0004a29826702b250dc074848707860efc218448780121ba4a19830d05ee074c2438e7c83a7016c01c85f30c2210fc0e9448780120f041e18ea7090e38aa0a3d4530c0200241e083c3077e124c0a38ea71c5639f40f69433061a0bdc243cd8b1c9e058418e89de828f002402d803907ae08b41e183bf0be6184421f814718ea01d43e287cf0cae0c8446a862f0c8218a43fd86e90d5a07b47408e6906c6121c73c449380120f041e183bf197632dc65881ed28660bdc65a831d06c22bfa244c5f3106511ae1178dce8897112c169819e886708ec14c893487e317f433b884d08350f6628e947c86b314442fb8b66822f10e408b408987b60224958434787e2219c468886b119a1ad42e49322835310fc148417f82fe06a40d3906282ff1c74916417d82fe05f428784f724bd0aa61cf86a509fe14349344215892612220f7c4b30ed907162228338836710cc02e81c4835b1f44334829c82eb3fe486d8339214905ce16289d082db1adc9b488fa82832a5c299413f817606dc41b8668815b0d6c52c8abd068e0b145e8816d0c8a2ecc5e18857104204fc056817316fa0d0c8ec814117aa1b0c3d1835908d62ee20a0cbc310b2235c0a0417394b20b145e8864517662f0c42b8821027e02b442c88d70db612d45ea81418e262f1c3558568827f07bc09f814116fa2f342b089e504962d840b5c663055102b63228bb3015a10941628bd114b2155c29b8bc310ae208442f87f310b61f9c10a8bc702561ac41a18b7d0ac227941258b610cc60aa40f581ad01622ef2056c537058a2f445e1885f0fe6216c45187e714b208544b880e917720d642a98bd5178e2f34095859b0b6e05040b59393036605d40b9876f015a0f6428d416d85820d6c52c8abd042a0b145e88bb307662f0c36187a310b61f9c1ac8bb911d22df409f834302da11ae29b854111222f321acc6c3058a2f4452c87130a6e154c5e38bcd025605043b9834311d22df20b6c16d02562f1a1a3c38514060d64322406380ba018a166c347058a0b320aac0410bd650fc323880681bb1d840aa402980520372151c2d30545008e011846a840b0b4c10242ad8c860ab21cec2c50739129e3c28a5688f71e3423d447f8476282223cc53f110111de028895c832300b40c8413d844204f2235c017123510d60168882885b1e9452e441d8a06283a204c2c5073a4abc9a7865487f3402c22c904a87db1d843af90d8812f11f404b8476879726d462a43c9879247cc2178fb6879310b42228fac878f28fc1e3800f09ee42121e3c4f50a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4a000c0970d2e1d84016875f0d86022c0e181b7008e027c07d82a10002107420286e6813f022c023809f148e025c34b8761005a17f4a598a148117027c045818f01161d843af87b9013e1e343ab82210235022e08582c10216027c523878d01a2025c04586cb0d861aac06c8341257614c40b8867c81b31d84085875f05c2027c3c680bb017a17f404b8e3d274e177434b86c30042291c0688761005a1d443ab875f2776036411783a10ab214c40fd808481b303448d2826101b20cdc154837e8217025c2fe8e3d0ec21d7c2ee87b90d2e1d5c08582c708761c843ee82550435042e11183d504561d3c03d8468813f1a5c3c68761005a1d7c6ef8b470346190430c86e1275213ec0ef408b812e1a5c3b0802d0bfa1d7c3618e3d021618640d1813d03be0c349b9809f01161064154c415033d022e0da808b14f1027e93f809f03be00b44ab413d8d2e1d8401685fd012e38f43af86c3222e2a5c372852b082a04f416a82a3043618143dc8720827b03ec09e421b8546278c187410b8ebe1d8410785370d86113454b40978d2e1e343b0802d0bfa193c1c784510ec200b432782c50bfa1d443af86c30ab2025c0168ddf09b2042c0fc8982812f0b1404b85cb08a61ff2107d3bb1bee077a0f9c55108c9000e00181f2831f52cc1ee418b8232157a063c4ff073e0aa406390f8830714dc3898a9682b3303461384bb1415014e13f844f08aa0fc47879466803f1a1c32882c5017e1904185887f0eaa0c241e287610eca1cec15e815907ae35441bf8443003e11cc0c58583150203141a9805326fe4c7c2aa8625129a071c5fe4053818a02fc208818f10e600c40298449222e05f40448182803f1904162847d0032007c95183ff00f601a20acc30b0eca19040ac869f088612ac10092b9109d056616280bf0c8219443aa8765078a0c2c107887f0612105c04b810b0956080495c83c106d2006ca5992a302b20c5403d8167152e071c4a6821b1819083e43f8309041e1a84272836f0b06025a20bc5fd082d11e660e8ad10b3630321f8c2c5017e12cc1ad84790d76193c3a883f088f30d6c25985fd058a02fc26288cb0cee1b5436b86d90c824eec268845508f113465c3819e898b12cc2fe87a90dfe09bc32d44b58f521c0413787090bfa0b1405f86bb109a0bca259d3bb09660af43d482c504ca08a444d44b386b601a2249c6410fe221a2243c75f0cb1085610a83c12676147c2b980f8868f17dc1a3447f8cb20c8436183b10cc911ee32c831f0c9111c67d584591f0911be04c84f10f5d11ae371817888cb4fc4163443f892e10fa22fc2bb16e1112e4598144888325e4544443f98f6017439f443b817e0b1c33a856485670acc163417d887605f47ec800e83db07b43df89ac86a70c1c1a942598cf209621ddd30f001e0eec7bd443b82fa249400784f521e104fe3b083ca8003000409f41ad800206b21f8c00107e1001e0008006886700046bb40958002025207bc00101ed10b600085e6829b00040a641238002048a210c0010f6d107600086c68837000452640d78002035a1ffc00108410fb6000873087d300043b843e580021a8a1b9c00106e50f7e0008904853b000414e43d7800223621e5c00112450f1600088ea87870004237439b80020e6a0cac00103290f0600086bc837700040dd43bf800222b21dac00114850e3e000842c8713000423d437f8002153a1b4c00111ed04f6000813c86c30004220411d800204721aac00113110c7e00088de8237000408d4317800216d2185c00111190c2600088c885e7000449742ef80021c1a174c00112110b4e00087da837300040dc42d180022262167c0010e150ad60008768828b00040a242ad8002200a150c0010cd109ee00083de82f300040bc42778002106a137c00107fd03d600080f484a300041f4422f80020da2115c001063d0856000830a84230004167420f8002084207cc00101f103c600080f0841b27dc10685470a82312a106c539151d082600088b08407000437d41fb883a09dc0b09332818f143406341bd88760f920cfc355144d062600088cb02461d2a0bac39d0189053e6a892c526b9048617983b281bb109444b4087810e0c5a065d3f1013a0ad2063c50b001d02667b780991ff24eec04c8ff921b6433c1eb85f3018e099c1329095214a08ac30880cb04a21234240838921b2434c69b8641053e1d6458f93e9001e435485887f50d1a080a063d0cf21b610fc06e80c7200a425206ed0bd219e00e486d843f01323fe486d848d0902436486986410eb22c7c00790d50de21a3427c91be818f099c13090bd0c66429204cc099212a436c13090a500b6099c85e8033088a03cc03a87c50f9e4a3c46a8bcb09d20c7400782f7216d026609090db0bea08ec050844501e6026400780dd21621c1414a80c7134e159c400804f214a234433f826507c21bc485e40dd8132003c86d8445024200cc05080dd134e079404e867f055605d206ec099001e436c22281210bfe0374869806321a238f415690db088a00cc050867f0d121a1c2d6817526ba0aac30e8265028f0a846a840dd8d72013a04cc0f321b6111409085ff0bea08ec01980a101ba1c1404c90d10f02018c33f804f21a503760508491134e0fb413f40998002436c04c90a50e2e19fc2208b4901ba1d5c1ef82368133190c0168e1b0c3a) (ReplayFast.packedGroup 6 0x19b44d7829704c2467c8cc81d322e502be3ad875f118900fe2ac875f0c5606ec3b2875b0e7606946fb8215015e47748eb866d23a61a3401f81ee815f1d6c3af85590c56069410a8235015e25941158adb0156271a115c0a7016227f2057cdf7014206ec3b2875f0e760e7411880af01fe02c451e829717c6466427c919a815f028456d8aa7015e28f414b919923361a3411541a58ebe1ba411a81bb0eca1cec08483190c02281c32b82ab0c8206942018ada855747747f891d2855304640bd425b836a29e4055866681b303642274013a0b217c434680132016281c8258f5509f205b2009d0590476004c18c8df7209508d611a864f0ca21d94016875302f211443358558846b019c32786510eca00b43a9817908a219ac88b422b89f207ba0ddc42526fe244207fc75f0c561e8c3a982790eca1d4c1ce89430ebe0b14190802d0cca180404d82cc81db195c300866480eb196436d831f0465019e7d9920300ea45f412d905301e603b422a845300ce467407f850515e2098489d40ff846a03fa033c61d0bae08dc321806f055623cc6a882e300ce067432b40ed84b6414c0798033156e01d48be8261227617d4076919d0a2a0a941ce91f713a206ec4a391ef0bc223e2076d05301e608ac076829523ca141444289d084b72adc03a917d0bae09843e1913b233a096c9c491e50552476414989c312fe12343208493148e480432d8657002e15d43d2868704ba027a154c07522fa175c130913b0bea096c9c491e5006e1f0c8ce823501664804246819b10ca21bc43392a1254a1f3c46888db23de258c97a84951a4a47dc320849d0cb61144185407585c2115c22282a9062601d49dd91e512fe0a440cd84b710ca4a3c9528d371a4a0a7c9f4919c862700e4189407585c20aa422b85d700ea49c44bf407580b6111403a82a90f9e21bc0cd8313a7764792154d4a1088a016c15442e1849609a422291f700b6175c14282a9a0a600cc07980750f9e21bc2448a0723c90a16024849284b74eec22a41d992ae0762094cc270d5e30da031c0e9059a09c408483cf0252096c0d380b123f247c40318fb484b7413c82681bb1ea908be224937e844709a415d81ada6ba14a40a741a98cb2121c3b2811881d703ac0d4918f2052462c0318f96835327c48b79019038a3e3a075d08d1fde495c075925082eb451c8bf922d20c23f144bd803d122504b64618451025904f649d81dd01e604f20a8c5350a924fca088c65d035904260888ff702124eec85f41119eda432c0798109217e229c2ff8111212609a42fa81a910c6430407f90c3090a0f8c0ba90af057a1a1c34488a9272903fe30e85ff0c8203fc0a886e31aa106a608490bf0cfe05d4242804f218505d608890930bea042485f85ff07c638f485741118212281c85f41099eda10e486585f30352088c0848ff701e608ba084d0cb0be63db421c822311ba2194952928f03521804088804902ea124c11790af0212430a117c2611a02428a111c1a9091e08bc7fb41a9822219fc0d4848d0cb2460c86441a9a12628b47b641759eda4fa43e1829f1a6e428a088c1a9215e088c7fb83e70f8601a40888481091a05d432c90c30ac64322088c2231fee06a485787c32146044486541a984463fdc0d4909304b60a4c85e80b31eda432421c848d2009096e0d482231fee424c7b6843908b23db421c909307ce120424690c32192190458f8759097e3d2a0d4c1a91ed908be024822e8353088c7fb8049035208be24090c30c02124a0d4d0cb007206a413090a28447088c865422b80fe17ec14a83bc84473db421b85f301e61322088cf6d022206a2103c689003d081663c8497101e21d20ddc445087d011601f8039008a3d3a0c2c31b165105462ff804f01de05e207fc2bd009d019e96b84230c32019a061c5f1121d00a61a080ff00520b1405f866a805303fc36183410c0a08cc32486d70daa00942f483b102861994300824704c204d401480c30a59050e1d88185274e0a1415241358c0215dc3904025844203fc1a086c30e2614dc315878f0f464bfc1198605076242ac4c6839d073616249d380d1084e0a9c49e8441004a0d0c2578b9a81ff0ec407f8223026a0d0430289f3093648cc4064135826a03fc05f82230f4a1a1c3a9864f0ca2238a09ac3410c0a088c07f8135058e1a1c12e8100826b000412d82bd0d4e04d2000c0010b2504d66448a2903ee081c94282050bb903fe11183410762022c07f813506aa0cd40dd4135876200b411085bb0b26096c4a881df026a10d207fc08b0762088c1a0814301fe164c0a8833c81ff088c1a08143073a022c1d8802d04420d54115822f066603fc4189281230503fe016824701fd08be0168313062204d430087e0845706fc05e80bb106e0a820ddc2611ae220c40dd4151805a05444b4422386821814218421795b6088c61384df042d088e9a18c28843715e421041fb90fe09420c7d1bb211e0a548b741558be205520b8c279059e22fc1344101820209a208dc22f010d03d607a83690a3e046a09bc041026d04f64e3888f143104de2f588070fc61ffc44a8325026e1654964411b8c4603e2085c5f707e503ee5d38ada81b3148c1bf409f84d20af445f40978a6e2a1454b408b8ea21d5c00080f902f217f47134001812e1d843af8001011649fc3c685871175022e00087610ebe)) (q (ReplayFast.packedGroup 6 0x17fc71384050cb2024400181e50ebe09441fb81a9014b1c4c36c835701ee114a048c003017e17fc027822f06421b12001c1e50bfe0b049da83211c4e195c02780d10c7e000c9dd822f1bee1c6c9438adb01fa099405b82cf05da1d8423080a5084a098c04889a481fb000c6fb93b527761c6c9438adb0bfe195c31f804f1c4e02bc031c22f2776034415d82c10a6212b49518a0700c6005c3d18170800717fc0278e2701a24ed415d82c103ca118c07e80af1bee19f429882cd076e04440338109262e056c0b18faf1f6a30846198b6f09322aa4136885f177a000c9d3819915b50446260811081fb4ed402785ff1c4e034416080b705da022c3b0937308122b6c1318099012314c40958084804f009c048851881bb190c5f7828a808b1e14178833a807b01145528f890066403a01dc03b008200f47ff403ba03200ec84f40938d3623b2035cf3300822282029c0b3102a1684444806b058a1a2400f80530126031c0ac409380d61a2400f805307e2157a035c8890126113c3208657012626e41908659026a168440a9467148e02cc24f849d081a0c2c06e94b3018a07241d4811d075e01ac91940dd86161d543ae80b301fa1564104870311ce25f495c40939112168440a80b301ba024c0aac0c71819024e32c875506421014a338a47016605540ab84a1012607fc0fb82030b05024ea3384a10eba291c049811d018a03f41c484d70aad055e0f98551075e03120aad467065a33c424e811d06163a7c3bb40dd82861744a338425038e1d8c1968cf1093a04740628e9f058a037432c85230615050e320865b040e195a09ac601050904be20f8553084501462b080511c0904461628531186a0d24160867c80f311a42e587fc80b343cc1918293053240f201ad0630be241243558711006a403418882c91eae05a4223840b006e04bca0d87eb100e2014400834f0c1a01643e6884511a201e41a69325043e0ca4a149318806b04447ab80992092418c2f880350269044682482f520863d5c831844702224a5a067c82b251e0c74067800d0ef504d60d09296822b058c284844702a904460b486f3063a0d34420884710561f34954819682071bc46a940ff8de20d1a07bca2303ad03c69da8df700f502ae00980af01e21d6c3af80ab01ee1b741a282c308d103de6fb801300521d6c3a9875f038e1d8c13d855f25fe044c06e40ab81ee0b0c0578468815302a40558aa681ef004c05780f10eca00b407b866b02ed03de0098029015e031407887650eb61d7c2028321058e03dc97f834503da0c640f382610aee04d4214867b1d7903de05780130052031407887650ebe03dc374937f23060b1c14f832100521cec1308577026a040c1008763264e05ec550809903d23fc482d40f78eca1d7c1f687350631030e0b080c281e31d94016875301e21944327846a81e302bc3b2875f01e2046423440f18ebe08ca064c6870a7502be02680af0ebe1c4c0648641009a178c2e98765005a28440cf40c980261d94118875f019218041aa843106220cc413440c980261d94118802d06aa1b8c218404d858a01343b2823100261d7c38989b91c4e26e43b2802d04a210c436f809b04e101361628013004a1d94016875b0b56101402693bb0bfe013c7b8871b05120fa407b404d858a1014190839d0ea61d944a18013004a16ac016875b0ebe113c026871b0192156411986650c0220f404d8641084600846f640c9858a004c01285230f96094415d80c8809b113c026852306a90136009802512163a7c3a9875b0ebe15643158649132a055c32084e3054100fe26585170726039a009c03f0ebe004c024c18300cd00fe3af80130e26019c11a83210eca00b43ad87530232445c22a845313720694503822306e5004e3ad875f118a01243b2802d009a004c2ac803f017a02ec088403f8eca00b411a8321009a01240098559034a0aec2f2861504a237dc50040138092013411085a7007e06ec3b2875b0ebe1cec315864904664bfc1da839b01a2004c9dd81bf0e6e113a026c0490b4e181401f823503761d943ad87530ebe1cec08c82c70c56192497f83b5002608a4a5981bf0396055c078829d048e1cba009d05700264142024c0491bee281c8c140498ebe00fc024905920ae1cec825804d20a21a3427c85f102da3d52026c049007e412c057823503761d943ad875f01fe013408c40ffa092416431592ff042a1394084904100860d62026c5ab0ae21d9401f804920920e74118837b080e098a024c23506421d6c3af93bb1216012499792ff0f6901263b2875f046a101474f802d0b5604543008049050a246201fc75b0ebe00fc97f855f0ebe1d940dd82350eb600fc97f80ff055200b419081a502860a7c22f804d01421c6c0e9804f1ee20fa20e9c7b5097d069604d840d1e4d050e07f875f0eca06ec11a875b007e4bfc15480a10bca094428f85230e361f04027844e809b0e743a98765128616ac016875b0ebe044c31a832f06aa091410a86e51c161994026899e81ff1d7c3ad803f25fe028411a876501fe088446282bb0c2a37dc982844f0bca148c12840ff846a1d943af818a807f00fc3af8559046608d420280ff073a15dc2f4814308fd03fe3af82330b4e181437480a1046a1d949d3847f140e074c0d280fe83a70c842f4852d02690696300832109c200b4074809b010a) (q (ReplayFast.packedGroup 6 0xfc002844902962032002c35b0306050401f811907620b9c17e806327760d5c133804f0682024c09884cb106a039c9f9853502a21e74095806b001e43ac0028ffd21721ab41ed8081027504c6206814a812705041ad8183222e00fc08c83a707620d5c1a8834104ca48cc265883501ce4fcc29a879d02563fb4002403f8282060c1ab835b00c6013c2ff845b06c20bfc182808b0d7e03140d28093222e156409882c7095200fa0d2c0bf04fa20d401f84cb0a6a04ac04c41998cb2022c062418388d2050605b814101164ed20a0c39d016e0bb4010814106c20bfc1be835b2712099c1608a03196600849da85871fba1d7c7b58a972229050605b826700420e740c187610ebe0d6c7ee83050281060e05b85fd03050656308808282c70f4c113414f8bfe196a0a2c3b907760f1c14a80f32372218c8d74125890a12448d9829522b9044e376857d072e0c0a023c469017e067c337811301360fc4328864f008e49fc0a2854d0aad044e0cf866f017e03ee328864f03f5034e9b1806281371944327887f061502162e985e30c821bf203dc55f018d018e010807a809b123c1b2402180420b140268455089e17f41b0831f1c4e09dc478404d804206541ce82c50cb2101419080d302c60134045876127761c6c13a8a070331009683084852435008616280d3032a19640268321004226e422986570136115432082bb27764a8c503871b003609a498184e7029d008616280d30cb20654026832101f61e8c31592ff0f1e00842e98641013623b409280250226018c0424113858a19643d181130349018e0ca804d058a11b40018063174d009616286590642034c01085d30136065407d878f009a1e8c97f864111da0094042835f277637dc4774125858a196419080d30042174c04d819501f61e3c02687a325fe1904476870f0b260c1c503846d010b0b140424021832a0b1432c80d301f61e3c3158405089618042ff844f0f46049401081a5857605c2092c1950d9a04ba07dc195058a19641608321009a15640d280850a62049407d827100061ed41af4125832a01341d8812481f719f416680fb1d1e08fa092c221041e2a4c2dd8125089d06560ca80b68343486c8a38637241d065e4f58590832b06543b0802d0ebe022c1ce82c5080a1a9c190858701a2065c13393bb0e3609d40ccc2cb12760b320cbc1950ec20b143af86a70bfa195c0cb87090eae113c1a88158832f11541338453032a1d84162831f0ebe1a9c3a882d126e617f432b839d01160d449dd87390a66119c4b98dfc832b17f4162818385fe00b442585d505de1b220bfd11700cd05de0f3826882eb02bc2c9416d80261d9a0a5c44f01fb17fc02784a9094a052c07e8e3a82973dc403d862b023104ce9dd844e824b10544a8407d8bb601f2023c0010d86133a003c305016e001c16a8468800f0b1416a816d0266049402381cf005a07440db81c30d0e3534003936f033d0496162816d06820b0c182835b06a2445c9dd82d5038e07c40a593bb0586074409286890d0e0f0421e8a71000a2f6a0b6c16d06b615620b6c16d27761fdc6e4416d9b9206dc15082d4807700ec80c908f064a420201ad065006a417a09bc45d20e5009e27a81368047006401340218042008a0b4c745105105960c9835c82c70b141b5415b856a0f920acc5e307bd052601981c481af035c61c413f832a0822088c3c3058a02fc2fe89fb0cb6048c5da40eb8a3e05e2053c2110345024605489d901622722001c09100061a242ff867f0fd2029c335865b132218fc9518a07002e027a053c35b012303ac001937f0d121a1c2ff82c3057a04441338df7254649c400c801b103a04fc048865b290227ec1a88087029203349cd88fd0b1a35e449d816481230b1415e85ff2546006440e8031003649c46fb826504ce0b0c212867f0fd21a24343864f077e0da404882e90291024639693f7012201640f180a713e240340538be3203a3fd427e901482af254c0e2900c82930d4423b413f80064dfc15e85ff2546006440e803124e237dc088826504ce0b0c07584250d121a1c33f821106c60bb4364820f269e2b6c1318099067e05d40bf81a7025327c48114111940e000c07586890d0e044410893730bfe0be43678751029209a2088c0eb1bee0c6207bc68702f2187c07740eb80060b149bf80eb13f652042ff82c30cfe1fa4052890302f21b2c0a18a0704d20d041a8835b0dce09f402f82fb08c6209c0948f2281d7000c161867f0fd24dfc05285ff120605e40a186890d0e193c3b28761061221fc6fb92a324e2006c018836901d608bc0be8c2681d7281c3d98425058a19fc1d880eb0b1e029c1e38c23042e29da053cadb014e02244d989e713fe137c4fc40a5858a17fc48181790d121a1c16182bd014a0f1449940a58c3609842ff89031d2a02946fb84532546005c12f8171066204fc11e40a5a90217fc32d82610286240c1178d51035a01bc13c833105064a9c3a7820103f20e0c4ab81d906c608f2051c3d10719024658e8b3716622cbc26f8a34800717fc1fb85ff26ee000c05f85ff009e0c84048827d1019024605181e50006024432c84050bfe389c3b0830b014a0c84373845301ee03f61d682c681ef4bec9fa40a3812203dc02785ff080a0c8432c8003017e03f40458adb018a028c406827d0a7903f6277811881ef) (ReplayFast.packedGroup 6 0x17d401b801d001e04248f686eb209a379c0c98088801f00dc121880111a20f8409b86f101e6015c007401da9121e0446784b10171006e2ff92a30036007401d803f290227ec99780ef01d500fe01d85ff2546007400d87a50c9e1a1c20d83690e560c2201dd37f004217fc951801d0036196420283211ee24cbc07a85530eba062a013c027211a481c87f91b924c249ac0b0829511c9009e01d848b21064004013909080774964876802724a500ce8b0915b0272426200fd3bb203200cc11791590be21bc407981b2802b0aec6a8400980520312003c55700cd0016004803b038e001c00f80b305fa1d940318015000a303431285a9180215c4326401f86b6007c00480630abd007e00f8005800a00240e3800700c61a1c16280bf152e27dc04d80150b45007e00282c5003e011c01f80c4808f001c17e800900c6071c00a8154803f00244a6801e807f0ec4003401f800e0bf400382ff0012031c6134007800a0024031826504ce19fc00f804706b6016401d806d000e0c1401e8a9700d601c460e84c3222a00fc3a18a1280e3007c01d800900c60d6c0368a97000e016413383fb00b2001416180470012018c0368341183a0bac162816f057a067406e8b290e32151443c406d800a1a2401d805906a20d6c0048063057a1a1c133806d085a30343a4819d033d01b6002801f057a077c9f4803b00b20d44023800900c6099c00a8749181900ee004803a808f007c002868701160af434482c506a2011c9f4800729664e9c08d40478012018c002801f058a011c04081c7152e0af4133806d272a0fea036c0050012007c0318081038e1a24343808b2156193c15e85df04820b7c17582d31819007e002800900c6099434386890586099c16280bf0cfe007c3278651018a00f402c817b06b6024c550872d04820c240b3931f00d5016600481c70077018c6e4401f800a00241618059003e001415e803b0c6a207201dc005058600240318f1d003e0b140c68267001200f40318265000a0b1433f809300da00ec4a5817280b307f4659403b80b2078c1488944803f099c004801f00e200f400282bd013a16cc0318265058619fc00a803b1966034a038c24f000900ee1c8889f0f11007e00282c303fa099c00480630b6632cc23c81a08013007c2ff80091d29007e0938009002a00141628071018a099c9bf80f124da007c21282650d0e1a24161867f06b60d44174808706ee03342d8803b01260f1c3c4403b827a2a9c4b580f32691005600286870d120d6c1e54009803e4dfc2128005058a01c406285ff04ca1a1c34482c304ce02fc33f864f077e4d8c0018df70032006c018828d06d2025401d805903c6028c22480f70f0a00243af82ed12760df424889f1012640547fa84f70df100261328005058a02fc2ff937f0146112407b86cb0d0e070429b864f26c600641468071018a007c13380950076078c02c81dd0d120efc00d8369006237dc0018425058619fc1a082e9010e27c400a80cd02be0024054809102923c8c4f44009845a407480a900720263fd42f880088147025401d80050c9e4d8c00c828d0bfe0b1405f82650d124dfc34383bf003e01c40628267222e24e204ac0050c9e007c9bf85ff04ca1a1c34482c5017e12d407d82f3089205a201dc00504ce0b0c34486870bfe01c49bf801f0c9e0b1405f8265077e37dc9b1801b00320a345538369000603146fe855908a614cc59f838f0ea6250c4c3816508dd007e01d80050d121d9434385ff0c9e0b1405f826526fe0efc9b1801b06d2026c00f82fd05fe15640be8b3e807701c400282c306b61a5400fc005058a01c49bf85ff057a09943438689017e007c321881d05160dd409688e302c6025200fc071003e028c2d8800500e2007c051827f05fa0bfc01d82c5018a099c0018125032e3d7a00fc2fd00e20bfc01d8005058a0314133926d26fe109413286890cfe007c3b28003024a3d847a889f11e9d00ee9b18005058a01c4062826724da4dfc21285ff04ca1a1c34480bf0cfe006c001814301ce1cec32783bf0eca0da409283c7022a120c01d4115a04a41ec4f8901281cf00142ff890302f2050c001801b058a01c40628267014627eca40835b06a20b9c27385b1032e1b9c09284a30a260f1c822908d211e34ac80c40d38132034c0ee805903c627c40ab40d3964e2a9a049d00d0252418a038c07126fd020600282c5008e157a038c5ff04ca0014343868904ce0b1405f867f084a01c4327808b077e0b5406980030032006c1468369168e057c040844901ee21fc2ac4081a6ee02fc47f926d2576024c07380810432096c01f40e7930a096c3778f60810317e439d81930cbe020487d88c124b902064f88081090a409a049c9290f3606d412d9401030e0c0481585f5049902068c6910b022a42a2038c071000a27ec2ff82c5017e03bc3448687055a520413f808108a6129c16783510dcd0206038800513f617fc16280bf01de1a2434382ad04fe034c6b9801b0a520da2038c005058a0b5400280f104fe17fc15e86870d120b1405f867f03be0adc2d689fb2902000c45c865b01de0bfc1a8826f26f601c4224808106b60dfa040c2c50a5205f4449407193de0adc132826708a601c40b886e70a3e0b34449858b028901ae844901713e2409a01fd10d1f1a45a419c916a800b19640a0818300c6)))) (q (q (ReplayFast.packedGroup 6 0x15fa02fc39301624c4a02dc1750c91016601b93870b9209ca028c043084a157c0e3404f83462842024c02103cd010e1628074807f0b044b3402f8c0e0faa006c02f0092007c01f8cb3242200348a480431a9a18dc90e4043809202643b5804e805f012400f803f196648440069149022e418a006c049004a180400f9211001a120432b8641243900361308cb31f8e007c90882670092010c831802f001a013e0cc92308087460402d91db01e6013495f85c30bee1f14918928f009e094a006c0990bee0f9c7e38cb30086476c0288161001a184a021c267259621bc40485f700864b448a4405182c20eaa024c04900ae014402482c520c624c4248811f245a0014057405780424e22028c00300933f1c9088439004201242478c008093001490882c50cb202bc916848d0091013e18e82f7238501262c49063003e19640008cb31801000600f8005004203140cc80010c920462023c01f0cb101162fe801f0ec20c9c4258120806b0084012c03f003f011400f80350bfa1a1c0128111057d011600f80350d121a1c2fe8025058a02fc002864f0cd61d441848559057d007e00f8025089d00d600f802508a6003c227401f800a007c16280bf006a19dc0128a971de6001400f8067058a02fc01a86770586259a01ac025058a02fc042819e803f007c01282c5017e00140cf80790cde4fc425580e3006a52044fd81a300d209242af4035804a067c33782c500f2043405f80850ca21e9439582af01f100960238049006a0094002844900d20b3416280450b661ca417d816f0b122274343868902f2078438c828f2726286462484b1186d011601a804929020014012804713f61124034806f025e13749ae8525114a2274162818100be0b34236835f05460984161817909e60bec2188045069236541098a7b069624aa024c047004a001497a804880970d7c6134047804a0014023804980d2287c1344047804a011c4b185230c3a19bc16280bf000a06242af40478d1219bc0238785058a02fc2078005004a06247874047800a00942248069057a19bc13093b302e23c3c0124035804a001411780350cde01a412e804a806b0094117800500d20094328889d0c4205e2012c2c5017e00140238025006a19ac002802902fd00d601a8051004a011c02482c51372115432d827f00fa16b43a78df7111500960238005009e00d402b89fb058a03143438049017e1a244dc845505863a54077827f000616b4100819127060e442d7858d0049015e01a82c50d0e02fc32880512766103c29d88430f4a0014082809e80a3011c002804fa6ba0402023c035058a02fc20980470d0e0c5a023c105006a520400287ab09ba012450d8318806b001401a896300d2001401a896302ed00d601a8005050100d600282bd0d121a1c02482c3058a02fc30e8261008e4bd46a8864b019217fc2fe86e502f200d406f821b0b5900d60e3832b0dca0b1405f805119aa365434c839102f600d2024c04f00ae079c15e804f000a01241344057857a013c00280690093258c024864a809f11540028101058a02fc0524049800a012417892d700970af46a84049858614a400288cb057a011c0bc80770bfe17f41b88287038e01ec047855f0091011e30e80050d0e1a2415e8146807f013c32c85ff000a20347138a07254e07e47be879880733d547cc82951f0900760028268801344bc01f8003224a17cc01c8005224210dc023865900124024244886b10ce2334468805715b600743af8761225a06ac891401d8e76012c378801c80af00140149120801300e40108659000a00248904047807e000c8928437180100fe01c803f2012123c2429125009e44a201fc005224200fc01080090cb100fe0029389224a19642468481225a44a405782e4807300fc01c912c807f011c89285ff000600fc9389008808f0b1400280470902123c89490090c6202cc1874047886e17cc16280bf0cfe00148908f830336219c46883e1264a1bc4895814d009500e633f80052242011c8928437091a00e47c1804b00e6066a023c003007e120c8048889225100e62fe82c5017e19fc002912107ce17cc21b848d0d0e1a241088f8300d200e40cd874d10ca219c304860f254a23440778237014e449c9928179221e44a4895863b113900fe01f85ff000a12448969377230500fe13f8485225100ee0c98c0916da0354056403395620d0c51240318a2203fa013c2c517ee0b1463783491529007e230800e803b18a42e486b28037008408c4019815e4ed200bd2f504d1003e00293bb045e37dc007801726fe4d8c50384250062006c00e8003003212140308fde802f003c6fb8003045e4eec0028a0726fe49b42128017092200767b18f4f1eaa3d840818f5a802f4eec2ff92a3001e006c11c400f940e003c6fb8003045e4eec00b8027003a12448b6801f22dd00769dd822f1bee003c0018017003a009e936901b20223fd480e8673018500769dd8003001e005c6fb84850032457c00d8032803300148c1827e802f00148058491090a44f489c801304fd003e00d800f1bee4eec2ff92a3003208ec001800504d2386c00e80270bfe4a8c00b823b000a00ec0a7865913f618f415e868904be141c18a403b847600148c1401d800a17fc0a18318801f006c6fb8003045e4eec002937f084a0084007867f01fa008433f880c801f) (ReplayFast.packedGroup 6 0x1431e8047002e006c5568269075a00b2000c01d008e004400a864100a64bb42d38000802b007400f8047000a0044302800d002a0ac43e1802f00624eec00c8405026612a4097802500350056023801f000a0044302800d04d2006400a801f0c0209844398e270045007600f801c805f007c0174031803e007400184548013007c62a8c27097a0022012c11d04b21fdc211400380060092017c003033100b600182b28057000c3cc4007800e048a013c0030bd100860018720803b000c2344019800608a200bc0071165005600194b28023000c062400d80060b1a005c003044d00260018a0a800f02fc001c005058a000c1608021033e054c3c98d1d01b6002411093c1017a02ec15d80a1001612e45b688191772082c32e883712ee001a005c021033e002400593c080130b14010800d0076002454a854718a9003600182c1161e0b14010879302a612e43d0877515a20e2c1e6805f0162217c42b885904761fcc410881b039a09ac15d8b6d10322ee450b8269049605ac0f581b1074e0d9a004c003058a0b04010815300762bbc0588009001a00444d0938900a100469dd8910801b008401d854b001a3d540338439085e412c117904c801b0b14001802100760b0401385c51341002600182c50042054c01d8aef01620b043c98393033e2f44006854b05762dd4008826d205e40c4013800913410036010800b8076000c16282c100ae01444d0891080130b042e288e90765000e010800900060144600400985820a9c00182c11222002c00e8015001200341ce8021003244d47d59199072a00dc02991e1002e12544438d248033002c00e801500120064006839d004203a43dd90051f0a44448a0913d00a6042c2fb913910ca340495282d7220d002e005800d23a644cc4889004803b002c00680e9003a474c899802b122226ec8ea401d92220b140108c190016002405082bb003a014c78581850dda2664330821d15521a1442c881b200a0a6c7d591df040a478200ac00b002a1d849da40159222229c00682690576005400e836d01d2474c3ef802a801700341ce80e9070a00b448882690576002c00a801d200a47a47d591990526300c8ef401d801a03a489a8f85227e2c5489b40158bfa008497a80770c3a1a74027400b801a244415d82690032008407482db001644d47c29141227a1eec0858c750a161d0c435805d117a44dc0178077002a0b64501400b92220e74010900523320a4c5924009801a00241c2801c80130aec006803d0e36152c1ce8021058a03a44888c190012064c5948433122e00e437689990cc208743428007033617cc289826910de31d426392f50fb2002c05a904c80132c3c15d800d073a008416280e9183200241fc8b1b08e22bf43318685018206ba004c39d001a00c448b9005001a402c1ce8917001200e415d871b0a960b1407483a7105e212c02291410bee31d4026805504be10ac1c14009801a00f41ce80e907661cec3b080af200a450489e900b2222142c03f840103de170434782f1001100c649f8746801b03a403582c104c22444018871b00c60184501917b001a474c01585f31a0100c63008021026a15bc068819e805f064c2d24007841a001a015c02b1f0e099c01f8cb31f760034017803100563e1c13080351f2a1404148830d03b500fe0158a071f0d00ee00f8c18805f00ac7c38a0700623e9400680051f5200ac7c382611f2a0c74308802f01321804083867f1f7632cc2f981db006a1334041850107de3f0c3748865251e20ac032810f1f7a3f04a2f83d90a3a1d7c35393db02b500be018802b1f0e00340028261061a1404212802f196500c60158f8705ea00ac7c380051f5200ec17b8fc90092003404c8fbb1966076c018403b804a3eec0ed8cb3001a00fc0128fbb00563e1c01a8195007500fe006802b1f0e00147d486f105ee3f2201ac01f00563e1c2408aad0c823efa015c03500560e740124035806a00ae7dd8cb3200a00147d4848f091a12047ab8fc51f7e00ac00c8630806b3e6c0068005004a00d407480571eae2bc424893b501563f12015c00d047602641a0802b1f860c640de8a451f7500ae020800d0486201446687ff0bea00fc0158fc90de205747e0851d09ca3e941fe80cf0a223e542b58fba8057007c015403f801a00b44248fbd020605347e4403b84c23e5200ec01d007600541a8803b002a152c38d80d7058200fc15d802100ee4bd44b182d90022025c501855f127225545958066807f00ec02180148077008401d82650a961c6c06b82c501d200b401f864500b606142be86ed070e0e9202dc5bd0aa100fe2a5871b01ae03a401f930501960894218805a807f0b140c2803f0af900ee132803b0a961c6c06b82c5005a0b744cb8021030a15f4036803f807e0e641c9830304621bb201fc0e91282212401f406d858a15f432281d511d2171437682c902260c0c42484751771016e4a083c90b7100ee132806f00da152c38d80d7058a03a41ce85fd0ec60b04038805b0f1e18ac1c08551030a15f418182bb007501c64b385b9128101be2a5871b01ae180c0378603016d01b62a5871b01ae113c30180b700d901be2cb8318809b441c026913480db113c1fa92911db101ae03586010ade050c068406b8042067a019c033159101a6291837880c71c6c2a580d680c30b141ce8601264e)) (q (ReplayFast.packedGroup 3 0x7400880150f0a1df400f8321005609a4152825700021d9c4a18664800300c40088047003a00543be80170002003c2a980050466004c005813f0eca0024023873b003a10940008031001e005c37480050466006c15384f30b9a13ac02c891f006616640c7401b90fa012a009c7850efa0014014801310fa05b461381b90119005e00f801d003600c400780470022005400b80190572008e00f85770c020c84018802101c20394034844e802f007400f8031001e011c00880150f0a1df4190800504d2005c023801d003e006c00cc3ad0019005e12a80d8802b007c002847b063e0c2c00d4011803a007c3c6831f080a) (q (ReplayFast.packedGroup 2 0x4a9c0ac852300d2355c51782f70d990006023801d002200543c2877d003e0c840188005002e154c1198001001a009c0048767266216ac0fa800b0b0219041d180ec8017139499b80868013007c00c40018062007400b8553001e007c202832105720004300857700424bec22740018572011c00280170466) (ReplayFast.packedGroup 1 0x1801d008e00043b08011003e0054002800703f24cc400680230055001e00e80470002007c2fe86570062004420280070b0e00543be8005089e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35515 : (runProg 6 (evenMask 217) (s35515,get4 s35515 0) p35515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6898 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4875 u102 102),Z7678,(R u79 Z748 79)⟩,⟨Z1782,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6280,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,Z7023,(R u1 Z201 1)⟩,⟨Z1046,(R (R Z5029 u76 76) u106 106),Z1046,Z1046⟩,⟨(R u40 Z1925 40),Z5907,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2865 40),Z6490,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z406,Z3874,Z7169,Z406⟩,⟨(R u90 Z1328 90),(R Z5341 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2148,Z6040,Z2148,Z2148⟩,⟨Z3101,Z6612,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4576 u48 48) u112 112),(R Z7350 u116 116),(R u79 Z645 79)⟩,⟨Z1497,Z5597,Z1497,Z1497⟩,⟨Z2343,Z6151,Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z6749 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,Z6920,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4913 u76 76),Z7718,(R u79 Z786 79)⟩,⟨Z1815,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1815,Z1815⟩,⟨Z2655,Z6328,Z2655,Z2655⟩⟩,⟨⟨Z247,Z3718,Z7052,Z247⟩,⟨Z1141,(R Z5078 u86 86),Z1141,Z1141⟩,⟨Z2019,(R Z5959 u68 68),Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6518,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,Z7215,(R u65 Z452 65)⟩,⟨Z1355,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1355,Z1355⟩,⟨Z2219,Z6067,Z2219,Z2219⟩,⟨(R u63 Z3138 63),(R Z6664 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z685,Z4706,Z7433,Z685⟩,⟨(R u90 Z1527 90),(R Z5637 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2370 u48 48),Z6184,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3273 63),(R Z6789 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z6959,(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R Z4953 u76 76),Z7758,(R Z887 u20 20)⟩,⟨(R u40 Z1835 40),(R (R Z5824 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6420,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,Z7109,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5137,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5990 u68 68),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3002,Z6552,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R Z4255 u86 86),Z7237,(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5401 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2251,(R Z6092 u116 116),Z2251,Z2251⟩,⟨Z3190,Z6698,Z3190,Z3190⟩⟩,⟨⟨Z707,Z4758,Z7577,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5680 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6212,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z6833 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z6988,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5003 u76 76) u102 102),(R Z7837 u116 116),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1886,Z5855,Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7132,(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5173 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2130 u106 106),(R Z6014 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6582,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R Z4310 u86 86),Z7271,Z579⟩,⟨Z1452,(R (R Z5450 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R u118 Z3221 118),(R (R Z6728 u68 68) u116 116),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z723,Z4836,Z7644,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6246,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z6862 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3496,Z6904,(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R (R Z4879 u48 48) u112 112),Z7684,(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5764 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2594,Z6292,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3689,(R Z7028 u116 116),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,Z5918,Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6495,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,Z7177,(R u1 Z415 1)⟩,⟨(R u90 Z1332 90),(R Z5350 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2152,Z6050,Z2152,Z2152⟩,⟨Z3113,(R Z6619 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z656 79),(R Z4618 u102 102),Z7361,(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5604 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z6754 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z6928,(R u65 Z29 65)⟩,⟨Z811,(R Z4919 u76 76),(R Z7724 u116 116),Z811⟩,⟨Z1821,(R (R Z5800 u102 102) u106 106),Z1821,Z1821⟩,⟨(R Z2671 u20 20),Z6336,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z262,Z3725,Z7060,Z262⟩,⟨(R Z1154 u24 24),(R Z5086 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5963 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z6524 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z470,Z4046,Z7219,Z470⟩,⟨Z1367,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1367,Z1367⟩,⟨Z2229,Z6072,Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z6674,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4733 u76 76),(R Z7441 u116 116),Z690⟩,⟨Z1536,(R (R Z5648 u48 48) u112 112),Z1536,Z1536⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6192,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3295 127),(R Z6818 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z6971,(R u65 Z67 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4979 u76 76),(R Z7763 u116 116),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1846,(R (R Z5834 u48 48) u112 112),Z1846,Z1846⟩,⟨(R u113 Z2743 113),Z6431,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3769,Z7114,(R (R Z299 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5144 u48 48) u112 112),Z1235,Z1235⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z5995 u68 68),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R Z3012 u106 106),(R Z6558 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4267 u86 86),(R Z7245 u116 116),(R u15 Z530 15)⟩,⟨Z1413,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1413,Z1413⟩,⟨Z2258,Z6100,Z2258,Z2258⟩,⟨Z3200,(R Z6707 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z711,Z4766,Z7604,Z711⟩,⟨(R Z1627 u24 24),(R Z5691 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),Z6218,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z6838 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z6993,(R u65 Z127 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5011 u76 76),Z7845,(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1893,(R (R Z5863 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6462,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3849,Z7144,Z353⟩,⟨(R u90 Z1316 90),(R Z5177 u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2135,(R (R Z6019 u68 68) u116 116),Z2135,Z2135⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨Z585,Z4426,(R Z7284 u116 116),Z585⟩,⟨Z1470,Z5463,Z1470,Z1470⟩,⟨Z2312,Z6131,Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R Z6733 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4855 u48 48) u112 112),(R Z7649 u116 116),(R u15 Z731 15)⟩,⟨Z1723,(R Z5724 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2537 113),Z6254,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z6874 u68 68),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z6908,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R Z4890 u48 48) u112 112),(R Z7694 u116 116),(R u79 Z757 79)⟩,⟨Z1798,(R Z5772 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2598 49),Z6306,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z7035 u116 116),(R u65 Z226 65)⟩,⟨Z1075,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1075,Z1075⟩,⟨(R u40 Z1939 40),Z5939,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2927 49),Z6502,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7190,(R u65 Z434 65)⟩,⟨(R u90 Z1336 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2156,Z6056,Z2156,Z2156⟩,⟨Z3120,Z6654,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z660 79),(R Z4654 u106 106),Z7387,(R u79 Z660 79)⟩,⟨Z1510,Z5615,Z1510,Z1510⟩,⟨Z2356,Z6166,Z2356,Z2356⟩,⟨(R u127 Z3259 127),(R Z6763 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z6935,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u76 76) u86 86),(R Z7731 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1826,Z1826⟩,⟨(R u49 Z2712 49),Z6406,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z267,Z3730,Z7071,Z267⟩,⟨(R u88 Z1161 88),(R (R Z5123 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2034 40),(R Z5970 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2986,Z6536,Z2986,Z2986⟩⟩,⟨⟨(R Z484 u26 26),(R Z4118 u76 76),Z7226,(R Z484 u26 26)⟩,⟨Z1382,(R (R Z5384 u86 86) u102 102),Z1382,Z1382⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u127 Z3163 127),(R Z6679 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4741 u76 76),Z7460,Z695⟩,⟨(R u90 Z1545 90),(R Z5656 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6198,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3317,(R Z6823 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z6976,(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z7791 u116 116),(R Z940 u20 20)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5845 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u118 Z2790 118),(R Z6440 u116 116),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3794,Z7119,(R u15 Z314 15)⟩,⟨(R Z1256 u26 26),(R (R Z5153 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2096,(R Z6000 u68 68),Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z6567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4279 u86 86) u102 102),Z7252,(R u79 Z555 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2267 u48 48),Z6106,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u118 Z3208 118),(R Z6715 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z715,(R Z4789 u86 86),(R Z7631 u116 116),Z715⟩,⟨(R u88 Z1643 88),(R (R Z5702 u48 48) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2525 113),(R Z6223 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3366,(R Z6844 u68 68),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3642,Z7000,(R Z139 u68 68)⟩,⟨Z1027,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1027,Z1027⟩,⟨Z1911,(R (R Z5870 u48 48) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6472,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3860,Z7158,Z364⟩,⟨(R u90 Z1320 90),(R (R Z5188 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2140,(R Z6028 u68 68),Z2140,Z2140⟩,⟨Z3086,(R Z6592 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z618,(R (R Z4497 u48 48) u112 112),(R Z7291 u116 116),Z618⟩,⟨Z1480,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1480,Z1480⟩,⟨Z2326,Z6136,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z6738 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4864 u48 48) u112 112),Z7656,(R u15 Z737 15)⟩,⟨Z1736,(R Z5737 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3454,(R Z6880 u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z6913,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R (R Z4900 u48 48) u112 112),Z7707,(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5783 u48 48) u112 112),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6314,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z7045,(R u65 Z237 65)⟩,⟨Z1093,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1093,Z1093⟩,⟨(R u40 Z1981 40),(R Z5955 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2943 113),Z6512,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3973 u76 76),Z7197,(R u65 Z446 65)⟩,⟨(R u90 Z1340 90),(R Z5362 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨Z3124,Z6659,Z3124,Z3124⟩⟩,⟨⟨Z678,(R Z4670 u106 106),Z7424,Z678⟩,⟨Z1520,(R Z5625 u106 106),Z1520,Z1520⟩,⟨Z2366,Z6172,Z2366,Z2366⟩,⟨(R u63 Z3265 63),(R Z6781 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z6941,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z7744,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1831 40),(R Z5817 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2719 49),Z6414,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3741,Z7102,Z272⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5129 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2042 40),(R Z5984 u68 68),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2991 u26 26),Z6546,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z512,(R Z4154 u102 102),Z7230,Z512⟩,⟨Z1389,(R (R Z5389 u86 86) u102 102),Z1389,Z1389⟩,⟨Z2244,Z6087,Z2244,Z2244⟩,⟨Z3175,Z6688,Z3175,Z3175⟩⟩,⟨⟨Z703,(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7483 u116 116),Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5668 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6203,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z6828 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z6981,(R u1 Z90 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z7816 u116 116),(R u84 Z950 84)⟩,⟨Z1873,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1873,Z1873⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6448,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,Z7124,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),(R Z5160 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2108,(R Z6010 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,(R (R (R Z4298 u48 48) u86 86) u112 112),Z7261,Z567⟩,⟨(R u90 Z1433 90),Z5432,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6118,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3215,(R Z6721 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z719,(R Z4797 u86 86),Z7638,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5708 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6232,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z6852 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3649,Z7012,(R Z166 u20 20)⟩,⟨Z1039,(R (R Z5023 u76 76) u102 102),Z1039,Z1039⟩,⟨(R Z1919 u102 102),Z5887,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6478,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3864,Z7163,(R Z374 u24 24)⟩,⟨(R u90 Z1324 90),(R Z5315 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2144,Z6034,Z2144,Z2144⟩,⟨Z3093,Z6607,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4538 u48 48) u112 112),Z7331,(R u15 Z622 15)⟩,⟨Z1492,Z5587,Z1492,Z1492⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z6743 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4870 u102 102),Z7663,(R u79 Z744 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5748 u48 48) u112 112),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,Z6890,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z6900,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4876 u106 106),(R Z7679 u116 116),(R u79 Z749 79)⟩,⟨Z1783,(R Z5759 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2575 113),(R Z6282 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3666,(R Z7024 u116 116),(R u1 Z206 1)⟩,⟨Z1048,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1048,Z1048⟩,⟨(R u40 Z1926 40),Z5911,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2876 40),Z6491,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z7171 u116 116),(R u1 Z408 1)⟩,⟨(R u90 Z1329 90),(R Z5342 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2149,Z6042,Z2149,Z2149⟩,⟨Z3107,Z6615,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4593 u102 102) u106 106),Z7352,(R u79 Z646 79)⟩,⟨Z1499,Z5598,Z1499,Z1499⟩,⟨Z2344,Z6152,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z6751 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z6921,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R Z4916 u76 76),Z7719,(R u79 Z787 79)⟩,⟨Z1817,(R (R Z5796 u102 102) u106 106),Z1817,Z1817⟩,⟨Z2664,Z6330,Z2664,Z2664⟩⟩,⟨⟨Z251,Z3719,Z7056,Z251⟩,⟨Z1142,(R (R Z5079 u86 86) u102 102),Z1142,Z1142⟩,⟨Z2022,(R Z5960 u68 68),Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z6519,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4006,Z7216,Z455⟩,⟨Z1356,(R Z5371 u86 86),Z1356,Z1356⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨(R u63 Z3139 63),Z6670,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z686,(R (R Z4710 u48 48) u112 112),Z7434,Z686⟩,⟨Z1530,(R (R Z5639 u48 48) u112 112),Z1530,Z1530⟩,⟨(R Z2371 u48 48),Z6186,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3291 127),(R Z6792 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z6960,(R u1 Z44 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4954 u76 76),Z7759,(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1836 40),(R (R Z5828 u48 48) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6426,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,Z7110,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5138,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5991 u68 68),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u90 Z3004 90),Z6554,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4262 u86 86),Z7238,(R u15 Z524 15)⟩,⟨Z1400,(R (R Z5402 u86 86) u106 106),Z1400,Z1400⟩,⟨Z2252,Z6097,Z2252,Z2252⟩,⟨Z3196,Z6699,Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4761 u106 106),(R Z7585 u116 116),Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5682,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z6214,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z6834 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R Z6989 u116 116),(R u1 Z103 1)⟩,⟨(R u84 Z998 84),(R Z5007 u76 76),Z7839,(R u84 Z998 84)⟩,⟨Z1887,(R (R Z5857 u48 48) u112 112),Z1887,Z1887⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,Z7133,(R u79 Z344 79)⟩,⟨Z1274,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1274,Z1274⟩,⟨(R Z2131 u106 106),(R Z6015 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6583,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z580,Z4327,Z7279,Z580⟩,⟨Z1453,(R Z5455 u102 102),Z1453,Z1453⟩,⟨Z2300,Z6127,Z2300,Z2300⟩,⟨Z3222,(R Z6730 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4845 u48 48) u112 112),Z7646,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5718 u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z6869 u68 68),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z6905,(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4885 u48 48) u106 106) u112 112),Z7689,(R u79 Z753 79)⟩,⟨Z1789,(R Z5768 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2595 49),Z6298,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z218,Z3690,Z7030,Z218⟩,⟨(R Z1071 u86 86),(R (R Z5040 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1933,Z5923,Z1933,Z1933⟩,⟨Z2912,Z6496,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),Z3880,Z7180,(R u1 Z420 1)⟩,⟨(R u90 Z1333 90),(R Z5351 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2153,Z6051,Z2153,Z2153⟩,⟨Z3116,(R Z6620 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z657 79),(R Z4621 u106 106),Z7366,(R u79 Z657 79)⟩,⟨Z1504,Z5607,Z1504,Z1504⟩,⟨Z2353,(R Z6158 u116 116),Z2353,Z2353⟩,⟨(R u127 Z3256 127),(R Z6756 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z6931,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4937 u76 76) u86 86),Z7726,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,(R Z5802 u102 102),Z1822,Z1822⟩,⟨(R Z2672 u20 20),(R Z6338 u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z263,Z3726,Z7062,Z263⟩,⟨(R u88 Z1156 88),(R Z5087 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),(R Z5964 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6532,Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4058 u76 76) u86 86),Z7222,Z472⟩,⟨Z1369,(R Z5380 u86 86),Z1369,Z1369⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6675,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R (R Z4735 u76 76) u86 86),Z7443,Z691⟩,⟨(R u90 Z1538 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6194,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R Z6819 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z6972,(R u65 Z68 65)⟩,⟨Z917,(R Z4981 u76 76),Z7765,Z917⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5839 u48 48) u106 106) u112 112),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R Z7115 u116 116),(R u15 Z305 15)⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨Z2083,(R Z5996 u68 68),Z2083,Z2083⟩,⟨Z3018,(R Z6559 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R Z4270 u86 86),Z7247,(R u15 Z531 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5410 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2262,Z6102,Z2262,Z2262⟩,⟨(R Z3201 u54 54),(R Z6708 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z712,(R Z4786 u86 86),Z7611,Z712⟩,⟨Z1629,(R Z5692 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6219,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z6839 u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z6996,(R u65 Z128 65)⟩,⟨Z1023,(R (R Z5012 u76 76) u102 102),(R Z7850 u116 116),Z1023⟩,⟨Z1894,(R (R Z5864 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6464,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3854,Z7147,Z354⟩,⟨(R u90 Z1317 90),(R (R Z5179 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2137,(R (R Z6020 u68 68) u116 116),Z2137,Z2137⟩,⟨Z3073,Z6588,Z3073,Z3073⟩⟩,⟨⟨Z587,(R (R Z4454 u48 48) u112 112),Z7286,Z587⟩,⟨Z1471,Z5465,Z1471,Z1471⟩,⟨Z2313,Z6132,Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R Z6735 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4857,Z7651,(R u15 Z732 15)⟩,⟨Z1733,(R (R Z5728 u48 48) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2538 113),Z6255,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R (R Z6875 u68 68) u116 116),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,Z6909,(R u1 Z15 1)⟩,⟨Z758,(R (R Z4894 u48 48) u112 112),Z7696,Z758⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6310,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3696,Z7041,(R u65 Z227 65)⟩,⟨Z1081,(R Z5050 u76 76),Z1081,Z1081⟩,⟨Z1942,(R Z5942 u116 116),Z1942,Z1942⟩,⟨(R u49 Z2930 49),Z6503,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7191,(R u65 Z437 65)⟩,⟨(R u90 Z1337 90),(R (R Z5356 u86 86) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R Z3121 u116 116),Z6655,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z671,(R (R (R Z4657 u48 48) u106 106) u112 112),Z7412,Z671⟩,⟨Z1514,(R (R Z5618 u102 102) u106 106),Z1514,Z1514⟩,⟨Z2357,Z6167,Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R Z6767 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,Z6936,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4942 u76 76) u86 86),Z7736,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1828,Z1828⟩,⟨(R u49 Z2713 49),Z6410,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z268,Z3735,Z7077,Z268⟩,⟨(R u88 Z1162 88),Z5125,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2036 40),(R Z5972 u68 68),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2987 u26 26),Z6538,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4126 u86 86),Z7227,(R u90 Z491 90)⟩,⟨Z1383,(R (R Z5385 u86 86) u102 102),Z1383,Z1383⟩,⟨Z2240,Z6083,Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R Z6680 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R (R Z4742 u76 76) u102 102),Z7464,Z696⟩,⟨(R Z1550 u86 86),(R (R Z5659 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6199,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3318,(R Z6824 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3602,Z6977,(R Z87 u68 68)⟩,⟨(R Z941 u20 20),(R Z4991 u76 76),(R Z7805 u116 116),(R Z941 u20 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5846 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6445,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3799,Z7120,(R u15 Z317 15)⟩,⟨(R Z1257 u26 26),(R Z5157 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2104,(R Z6006 u68 68),Z2104,Z2104⟩,⟨(R u63 Z3037 63),Z6568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4286 u86 86) u106 106),Z7253,(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),(R Z5415 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2276,Z6108,Z2276,Z2276⟩,⟨(R u118 Z3211 118),(R Z6716 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z716,(R (R Z4790 u86 86) u102 102),Z7633,Z716⟩,⟨(R u88 Z1649 88),(R (R Z5703 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2526 113),(R Z6224 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3370,(R (R Z6845 u68 68) u116 116),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3644,(R Z7006 u116 116),(R Z162 u20 20)⟩,⟨Z1031,(R Z5019 u76 76),Z1031,Z1031⟩,⟨Z1912,Z5879,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6474,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3861,Z7159,(R u40 Z366 40)⟩,⟨(R u90 Z1321 90),(R (R Z5189 u48 48) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨Z3087,Z6598,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4498 u48 48) u112 112),Z7295,(R u15 Z619 15)⟩,⟨Z1481,Z5494,Z1481,Z1481⟩,⟨Z2327,Z6138,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z6739 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4866,(R Z7657 u116 116),(R u15 Z741 15)⟩,⟨Z1737,(R (R Z5739 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2544 49),Z6262,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R (R Z6882 u68 68) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z6914 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4908 u76 76),Z7708,(R u15 Z763 15)⟩,⟨Z1812,(R (R Z5784 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6318,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7047,(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5075 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1989,(R Z5956 u68 68),Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6514,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3975 u76 76),Z7198,(R u65 Z447 65)⟩,⟨Z1341,(R Z5363 u86 86),Z1341,Z1341⟩,⟨Z2214,Z6063,Z2214,Z2214⟩,⟨(R u63 Z3127 63),Z6660,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,(R (R Z4678 u48 48) u112 112),Z7428,Z680⟩,⟨(R Z1521 u26 26),(R (R Z5628 u48 48) u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2367,Z6174,Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R Z6782 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z6942,(R u1 Z40 1)⟩,⟨Z864,(R (R Z4949 u76 76) u86 86),Z7754,Z864⟩,⟨Z1832,(R Z5818 u106 106),Z1832,Z1832⟩,⟨(R Z2724 u54 54),Z6416,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z275,Z3745,Z7106,Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5131 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2043 40),(R Z5986 u68 68),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2992,Z6547,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),(R Z4162 u106 106),Z7233,(R u15 Z513 15)⟩,⟨Z1390,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1390,Z1390⟩,⟨Z2245,Z6088,Z2245,Z2245⟩,⟨Z3177,(R Z6690 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z704,(R Z4749 u76 76),Z7485,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5671,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6204,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R Z6829 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z6982,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R Z5000 u76 76),Z7833,(R u84 Z951 84)⟩,⟨Z1874,(R Z5852 u106 106),Z1874,Z1874⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6450,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R Z7125 u116 116),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2109,(R Z6011 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z6578,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z569,(R Z4306 u86 86),Z7266,Z569⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5436 u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6120,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u118 Z3217 118),(R Z6722 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z720,(R Z4798 u86 86),(R Z7640 u116 116),Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6234,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z6853 u68 68) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3651,(R Z7013 u116 116),(R Z167 u20 20)⟩,⟨Z1043,(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),Z1043,Z1043⟩,⟨(R Z1920 u102 102),Z5891,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6480,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3866,(R Z7164 u116 116),(R u88 Z382 88)⟩,⟨(R u90 Z1325 90),(R Z5316 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2145,Z6035,Z2145,Z2145⟩,⟨Z3094,Z6608,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z630 15),Z4550,Z7332,(R u15 Z630 15)⟩,⟨Z1494,(R Z5591 u106 106),Z1494,Z1494⟩,⟨Z2339,Z6147,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z6744 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4871 u102 102),Z7673,(R u79 Z745 79)⟩,⟨(R Z1762 u106 106),(R (R Z5749 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2551 49),Z6274,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z6895,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z6901,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4877,Z7681,(R u79 Z750 79)⟩,⟨Z1786,(R Z5761 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2576 113),Z6290,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3668,Z7026,(R u1 Z207 1)⟩,⟨Z1064,(R Z5035 u76 76),Z1064,Z1064⟩,⟨(R u40 Z1928 40),Z5914,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6492,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z411 1),Z3876,Z7173,(R u1 Z411 1)⟩,⟨(R u90 Z1330 90),(R (R Z5345 u86 86) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2150,Z6043,Z2150,Z2150⟩,⟨Z3109,Z6616,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4606 u48 48) u102 102) u112 112),Z7356,(R u79 Z647 79)⟩,⟨Z1500,(R Z5599 u102 102),Z1500,Z1500⟩,⟨Z2345,Z6154,Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z6752 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,Z6924,(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7722,(R u79 Z792 79)⟩,⟨Z1818,(R (R Z5797 u102 102) u106 106),Z1818,Z1818⟩,⟨(R Z2669 u20 20),Z6331,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z255,Z3722,Z7057,Z255⟩,⟨(R Z1151 u24 24),(R (R Z5081 u86 86) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5961 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6520,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R Z4014 u102 102),Z7217,Z459⟩,⟨Z1364,(R (R Z5373 u86 86) u102 102),Z1364,Z1364⟩,⟨Z2224,Z6070,Z2224,Z2224⟩,⟨(R u63 Z3140 63),Z6671,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R (R Z4714 u48 48) u112 112),Z7439,Z688⟩,⟨(R u90 Z1532 90),(R (R Z5643 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2374 u48 48),Z6188,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3292 127),(R Z6807 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z6967,(R u1 Z45 1)⟩,⟨(R Z889 u26 26),(R Z4955 u76 76),(R Z7760 u116 116),(R Z889 u26 26)⟩,⟨(R u40 Z1837 40),(R (R Z5832 u48 48) u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2738 113),Z6428,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3765,Z7112,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5139 u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2053 40),(R Z5992 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u90 Z3006 90),Z6555,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4263 u86 86),Z7243,(R u15 Z525 15)⟩,⟨Z1401,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1401,Z1401⟩,⟨Z2256,Z6098,Z2256,Z2256⟩,⟨(R Z3198 u54 54),Z6700,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z709,Z4763,Z7587,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5683 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z6215,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z6835 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z6991,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z7841 u116 116),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1891,(R (R Z5858 u48 48) u112 112),Z1891,Z1891⟩,⟨(R u63 Z2820 63),Z6458,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7134 u116 116),(R u79 Z346 79)⟩,⟨Z1287,(R Z5175 u106 106),Z1287,Z1287⟩,⟨(R Z2133 u106 106),(R Z6016 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6584,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,(R (R Z4354 u48 48) u112 112),Z7282,Z581⟩,⟨Z1464,(R Z5457 u106 106),Z1464,Z1464⟩,⟨Z2303,Z6128,Z2303,Z2303⟩,⟨(R u118 Z3223 118),(R Z6731 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4849,Z7647,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6250,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z6870 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z6906,(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R Z4888 u106 106),Z7692,(R u79 Z754 79)⟩,⟨Z1796,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z6302,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z7031 u116 116),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5041 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1935 40),Z5930,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2920 49),Z6498,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3881,Z7183,(R u1 Z423 1)⟩,⟨(R u90 Z1334 90),(R Z5352 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2154,Z6052,Z2154,Z2154⟩,⟨(R Z3118 u116 116),Z6627,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4634 u48 48) u112 112),Z7372,(R u79 Z658 79)⟩,⟨Z1508,Z5611,Z1508,Z1508⟩,⟨Z2354,(R Z6159 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z6759 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z6933,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4939 u76 76) u86 86),(R Z7727 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1824 40),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2673 u20 20),Z6346,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z264,Z3727,Z7067,Z264⟩,⟨(R u88 Z1158 88),(R (R Z5098 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2031 40),(R Z5966 u68 68),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2968,Z6534,Z2968,Z2968⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4059 u76 76) u86 86),Z7223,(R Z480 u26 26)⟩,⟨Z1370,(R (R Z5382 u86 86) u102 102),Z1370,Z1370⟩,⟨Z2236,Z6079,Z2236,Z2236⟩,⟨(R u127 Z3154 127),Z6676,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R Z4738 u76 76),Z7452,Z692⟩,⟨(R u90 Z1539 90),Z5653,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6195,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3299 127),(R Z6820 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,Z6973,(R u65 Z69 65)⟩,⟨Z934,(R (R Z4982 u76 76) u102 102),(R Z7767 u116 116),Z934⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5841 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7117,(R u15 Z308 15)⟩,⟨Z1248,Z5147,Z1248,Z1248⟩,⟨Z2084,(R Z5998 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3023 63),(R Z6560 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4271 u86 86),Z7249,(R u79 Z550 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2263 u48 48),Z6103,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3202 u54 54),(R Z6713 u68 68),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z713,(R Z4787 u86 86),Z7626,Z713⟩,⟨(R Z1630 u24 24),(R (R Z5694 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2520 49),Z6220,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3357,(R Z6842 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z6997,(R u65 Z129 65)⟩,⟨Z1025,(R (R Z5014 u76 76) u106 106),Z1025,Z1025⟩,⟨Z1896,(R (R Z5865 u48 48) u112 112),Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z6470,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z357 40),Z3858,(R Z7149 u116 116),(R u40 Z357 40)⟩,⟨(R u90 Z1318 90),(R (R Z5183 u48 48) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2138,(R Z6026 u68 68),Z2138,Z2138⟩,⟨Z3082,(R Z6590 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z588,Z4466,(R Z7287 u116 116),Z588⟩,⟨Z1478,(R (R Z5469 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6736 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4859 u102 102),Z7654,(R u15 Z734 15)⟩,⟨Z1734,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2540 113),Z6256,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3441,(R Z6877 u68 68),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z6911,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z4898 u48 48) u112 112),(R Z7702 u116 116),(R u15 Z759 15)⟩,⟨Z1800,(R (R Z5775 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,Z7042,(R u65 Z232 65)⟩,⟨Z1082,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1082,Z1082⟩,⟨Z1977,(R Z5943 u116 116),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6510,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7192,(R u65 Z440 65)⟩,⟨(R u90 Z1338 90),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2191,Z6059,Z2191,Z2191⟩,⟨(R Z3122 u116 116),Z6656,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z676,(R (R (R Z4658 u48 48) u106 106) u112 112),Z7422,Z676⟩,⟨Z1515,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1515,Z1515⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z6768 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z6938,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z7738 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1829 40),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2717 49),Z6411,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z269,Z3737,Z7081,Z269⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨(R u40 Z2037 40),(R Z5978 u68 68),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2989 u26 26),Z6539,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z4142,Z7228,(R u90 Z502 90)⟩,⟨Z1387,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z1387,Z1387⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6686,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R Z4743 u76 76),Z7475,Z697⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3319,(R Z6825 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6978,Z88⟩,⟨(R u84 Z948 84),(R (R Z4995 u76 76) u106 106),Z7811,(R u84 Z948 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6446,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7122,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R (R Z5158 u102 102) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2105,(R Z6007 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3045 127),Z6570,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u86 86),(R Z7254 u116 116),(R u79 Z557 79)⟩,⟨(R u84 Z1429 84),(R Z5417 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6110,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u118 Z3212 118),(R Z6719 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z717,(R (R Z4792 u86 86) u106 106),Z7634,Z717⟩,⟨Z1655,(R (R Z5704 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6230,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z6847 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3645,Z7008,(R Z164 u20 20)⟩,⟨Z1032,(R Z5020 u76 76),Z1032,Z1032⟩,⟨Z1913,Z5882,Z1913,Z1913⟩,⟨(R u127 Z2847 127),Z6475,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3862,(R Z7160 u116 116),(R u40 Z368 40)⟩,⟨(R u90 Z1322 90),Z5190,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2142,Z6031,Z2142,Z2142⟩,⟨Z3089,Z6599,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z620 15),Z4510,Z7296,(R u15 Z620 15)⟩,⟨Z1482,(R (R Z5503 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2329,Z6139,Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z6740 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4868 u102 102),Z7659,(R u79 Z742 79)⟩,⟨Z1754,(R (R Z5743 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2545 49),Z6264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z6884,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z6916,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4910 u76 76),(R Z7709 u116 116),(R u15 Z764 15)⟩,⟨Z1813,(R (R Z5785 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6319,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7048,(R u65 Z239 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5076 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2015,(R Z5957 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6515,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R Z7199 u116 116),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5364 u86 86) u102 102),Z1343,Z1343⟩,⟨Z2217,Z6064,Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z6662 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z682,(R (R Z4680 u48 48) u112 112),Z7429,Z682⟩,⟨(R Z1522 u26 26),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2368,Z6176,Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R Z6785 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z6943 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4950 u76 76) u86 86),Z7755,(R (R Z885 u20 20) u26 26)⟩,⟨Z1833,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6418,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z284,Z3746,Z7107,Z284⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5134 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2046 40),(R Z5987 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u90 Z2995 90),Z6548,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4174 u48 48) u112 112),Z7234,(R u15 Z517 15)⟩,⟨Z1392,(R (R Z5398 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2246,(R Z6090 u116 116),Z2246,Z2246⟩,⟨Z3183,(R Z6691 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z705,(R Z4752 u86 86),(R Z7487 u116 116),Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6210,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z6830 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z6984,(R u1 Z92 1)⟩,⟨(R u84 Z952 84),(R Z5001 u76 76),(R Z7834 u116 116),(R u84 Z952 84)⟩,⟨Z1881,(R (R Z5853 u48 48) u112 112),Z1881,Z1881⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6452,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,Z7127,(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z5165 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2121,(R Z6012 u68 68),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z6579,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z573,(R Z4307 u86 86),Z7268,Z573⟩,⟨(R u84 Z1438 84),(R (R Z5439 u48 48) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6122,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u118 Z3218 118),(R Z6726 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z721,Z4827,Z7642,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5713 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6242,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z6855 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3661,Z7015,Z194⟩,⟨Z1044,(R (R Z5027 u76 76) u102 102),Z1044,Z1044⟩,⟨(R Z1922 u102 102),Z5895,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,(R Z6482 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),Z3868,Z7166,(R u88 Z393 88)⟩,⟨(R u90 Z1326 90),(R Z5317 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2146,Z6036,Z2146,Z2146⟩,⟨Z3096,Z6610,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),Z4558,Z7338,(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5594 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2340,Z6148,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4872 u48 48) u102 102) u112 112),Z7674,(R u79 Z746 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5754 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6276,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3467,Z6896,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z6902,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),Z4878,(R Z7682 u116 116),(R u79 Z751 79)⟩,⟨Z1787,Z5762,Z1787,Z1787⟩,⟨(R u113 Z2577 113),Z6291,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,Z7027,(R u1 Z211 1)⟩,⟨Z1065,(R (R Z5037 u76 76) u106 106),Z1065,Z1065⟩,⟨Z1929,Z5915,Z1929,Z1929⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6494,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7176,(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2151,Z6044,Z2151,Z2151⟩,⟨Z3110,(R Z6618 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),(R Z4610 u102 102),Z7357,(R u79 Z648 79)⟩,⟨Z1502,(R Z5601 u106 106),Z1502,Z1502⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6753 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z6927,(R u65 Z28 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4918 u76 76),Z7723,(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1819 40),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2670 u20 20),Z6334,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z261,Z3724,Z7058,Z261⟩,⟨(R Z1153 u24 24),(R (R (R Z5084 u48 48) u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5962 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6522 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z463,(R (R Z4034 u48 48) u112 112),Z7218,Z463⟩,⟨Z1366,(R (R Z5375 u86 86) u106 106),Z1366,Z1366⟩,⟨Z2225,Z6071,Z2225,Z2225⟩,⟨(R u127 Z3151 127),Z6672,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R (R Z4718 u48 48) u112 112),Z7440,Z689⟩,⟨(R u90 Z1533 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2384,Z6190,Z2384,Z2384⟩,⟨(R u127 Z3294 127),(R Z6817 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3586,Z6970,(R u65 Z66 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4964 u76 76),Z7762,(R u90 (R u84 Z904 84) 90)⟩,⟨Z1838,(R (R Z5833 u48 48) u112 112),Z1838,Z1838⟩,⟨(R u113 Z2739 113),Z6430,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3767,Z7113,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5141 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5994 u68 68),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u90 Z3009 90),Z6556,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4266 u86 86),Z7244,(R u15 Z529 15)⟩,⟨Z1404,(R Z5406 u86 86),Z1404,Z1404⟩,⟨Z2257,Z6099,Z2257,Z2257⟩,⟨(R Z3199 u54 54),(R Z6706 u116 116),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z710,(R (R Z4764 u48 48) u112 112),Z7596,Z710⟩,⟨Z1606,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6216,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R (R Z6836 u68 68) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z6992,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5010 u76 76),(R Z7843 u116 116),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1892,(R (R Z5859 u48 48) u112 112),Z1892,Z1892⟩,⟨(R u63 Z2824 63),Z6460,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3848,Z7136,Z349⟩,⟨(R u90 Z1315 90),(R Z5176 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2134 u106 106),(R (R Z6018 u68 68) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6586,Z3068,Z3068⟩⟩,⟨⟨Z582,Z4423,Z7283,Z582⟩,⟨Z1465,Z5462,Z1465,Z1465⟩,⟨Z2304,Z6130,Z2304,Z2304⟩,⟨Z3226,(R Z6732 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z730 15),(R Z4850 u102 102),Z7648,(R u15 Z730 15)⟩,⟨Z1712,(R Z5723 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6252,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z6873 u68 68),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,Z6907,(R u1 Z11 1)⟩,⟨(R u79 Z755 79),Z4889,Z7693,(R u79 Z755 79)⟩,⟨Z1797,(R Z5771 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2597 49),Z6304,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3692,Z7033,(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1937 40),Z5935,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2921 49),Z6500,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7189,(R u1 Z426 1)⟩,⟨(R u90 Z1335 90),(R Z5353 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2155,Z6054,Z2155,Z2155⟩,⟨(R Z3119 u116 116),Z6628,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4636 u48 48) u112 112),Z7373,(R u79 Z659 79)⟩,⟨Z1509,(R (R Z5613 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2355,(R Z6160 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3258 127),(R Z6760 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z6934,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4940 u76 76) u86 86),Z7729,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1825 40),(R Z5805 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2700,Z6402,Z2700,Z2700⟩⟩,⟨⟨Z266,Z3729,Z7070,Z266⟩,⟨(R u88 Z1159 88),Z5116,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2033 40),(R Z5968 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2977,Z6535,Z2977,Z2977⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7224 u116 116),(R Z483 u26 26)⟩,⟨Z1381,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1381,Z1381⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R Z6678 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4740 u76 76),Z7457,Z694⟩,⟨Z1542,(R Z5654 u102 102),Z1542,Z1542⟩,⟨(R (R Z2398 u102 102) u112 112),Z6196,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3316 u112 112),(R Z6821 u68 68),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z6974,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4984 u76 76) u106 106),(R Z7788 u116 116),Z935⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u118 Z2781 118),(R Z6438 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,Z7118,(R u15 Z309 15)⟩,⟨Z1254,(R Z5148 u102 102),Z1254,Z1254⟩,⟨Z2095,(R Z5999 u68 68),Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z6566,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4278 u86 86) u102 102),Z7251,(R u79 Z551 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2264 u48 48),Z6104,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3203 u54 54),(R Z6714 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z714,(R Z4788 u86 86),Z7629,Z714⟩,⟨(R Z1631 u24 24),(R (R Z5698 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6222 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6843 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z6998 u116 116),(R u65 Z130 65)⟩,⟨Z1026,(R Z5015 u76 76),Z1026,Z1026⟩,⟨Z1897,(R (R Z5869 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6471,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u40 Z360 40),Z3859,Z7151,(R u40 Z360 40)⟩,⟨(R u90 Z1319 90),(R (R Z5187 u48 48) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2139,(R Z6027 u68 68),Z2139,Z2139⟩,⟨Z3085,(R Z6591 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z590,Z4470,Z7289,Z590⟩,⟨Z1479,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1479,Z1479⟩,⟨Z2319,Z6135,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z6737 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4863,Z7655,(R u15 Z735 15)⟩,⟨Z1735,(R Z5736 u106 106),Z1735,Z1735⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3451,(R (R Z6878 u68 68) u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z6912,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R (R Z4899 u48 48) u112 112),Z7704,(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5779 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6312,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,Z7043,(R u65 Z233 65)⟩,⟨Z1084,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1084,Z1084⟩,⟨(R u40 Z1978 40),(R Z5954 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2940 113),Z6511,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3959 u48 48) u112 112),Z7196,(R u65 Z441 65)⟩,⟨(R u90 Z1339 90),(R Z5361 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2210,Z6060,Z2210,Z2210⟩,⟨(R Z3123 u116 116),Z6658,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z677,(R (R (R Z4660 u48 48) u106 106) u112 112),Z7423,Z677⟩,⟨Z1516,(R Z5623 u102 102),Z1516,Z1516⟩,⟨Z2365,Z6170,Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R Z6775 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z6940,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7743,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1830 40),(R (R (R Z5813 u48 48) u102 102) u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2718 49),Z6412,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z270,Z3739,Z7096,Z270⟩,⟨Z1181,Z5128,Z1181,Z1181⟩,⟨(R u40 Z2040 40),(R Z5982 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2990 u26 26),Z6540,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4146,Z7229,(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5388 u86 86) u102 102),Z1388,Z1388⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨(R u127 Z3166 127),Z6687,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R (R Z4744 u76 76) u106 106),Z7482,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6202,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R Z6826 u68 68) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z6979 u116 116),(R u1 Z89 1)⟩,⟨(R u84 Z949 84),(R Z4997 u76 76),(R Z7812 u116 116),(R u84 Z949 84)⟩,⟨Z1871,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1871,Z1871⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6447,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3809,Z7123,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5159 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2107,(R Z6008 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4294 u86 86),Z7256,(R Z562 u76 76)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5431,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6112,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3214 118),(R Z6720 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z718,(R (R (R Z4795 u48 48) u86 86) u112 112),Z7637,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5707,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6231,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z6851 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3647,Z7011,(R Z165 u20 20)⟩,⟨Z1038,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1038,Z1038⟩,⟨(R Z1918 u102 102),Z5883,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6476,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3863,Z7162,(R u40 Z371 40)⟩,⟨(R u90 Z1323 90),(R Z5314 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2143,Z6032,Z2143,Z2143⟩,⟨Z3091,Z6600,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),(R Z4526 u106 106),Z7306,(R u15 Z621 15)⟩,⟨Z1491,(R (R Z5504 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z6742 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4869 u102 102) u106 106),Z7662,(R u79 Z743 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5747 u48 48) u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2549 49),Z6270,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z6889,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z6917,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z4912 u76 76) u102 102),Z7711,(R u15 Z766 15)⟩,⟨Z1814,(R (R Z5789 u102 102) u106 106),Z1814,Z1814⟩,⟨(R Z2645 u116 116),Z6326,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z244,Z3706,Z7049,Z244⟩,⟨Z1129,(R Z5077 u86 86),Z1129,Z1129⟩,⟨Z2016,(R Z5958 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6516,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3986 u86 86),Z7201,(R u65 Z450 65)⟩,⟨Z1344,(R (R Z5366 u86 86) u106 106),Z1344,Z1344⟩,⟨Z2218,Z6066,Z2218,Z2218⟩,⟨(R u63 Z3137 63),(R Z6663 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z683,(R (R Z4694 u48 48) u112 112),(R Z7431 u116 116),Z683⟩,⟨(R Z1525 u26 26),(R Z5636 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2369 u48 48),Z6182,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3271 63),(R Z6788 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,Z6945,(R u1 Z42 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4951 u76 76) u86 86),(R Z7756 u116 116),(R (R Z886 u20 20) u26 26)⟩,⟨Z1834,Z5823,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6419,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3747,Z7108,(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),Z5136,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2049 40),(R Z5988 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u90 Z2998 90),Z6551,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R Z7235 u116 116),(R u15 Z518 15)⟩,⟨Z1393,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1393,Z1393⟩,⟨Z2250,(R Z6091 u116 116),Z2250,Z2250⟩,⟨Z3189,(R Z6692 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z706,Z4757,Z7573,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5679 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6211,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z6831 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z6987,(R u1 Z100 1)⟩,⟨Z969,(R Z5002 u76 76),Z7836,Z969⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨Z2806,Z6454,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7131,(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z5168 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2128,(R Z6013 u68 68),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,(R Z4308 u86 86),(R Z7269 u116 116),Z576⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6124,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u118 Z3220 118),(R Z6727 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z722,(R Z4831 u106 106),Z7643,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5715,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3415,(R Z6857 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3663,Z7022,(R u1 Z200 1)⟩,⟨Z1045,(R (R Z5028 u76 76) u102 102),Z1045,Z1045⟩,⟨Z1923,Z5903,Z1923,Z1923⟩,⟨Z2859,(R Z6484 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3873,(R Z7167 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1327 90),(R Z5340 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2147,Z6038,Z2147,Z2147⟩,⟨Z3100,Z6611,Z3100,Z3100⟩⟩,⟨⟨Z643,(R (R Z4574 u48 48) u112 112),Z7349,Z643⟩,⟨Z1496,Z5596,Z1496,Z1496⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z6747 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4874 u102 102),Z7677,(R u79 Z747 79)⟩,⟨Z1765,(R Z5755 u102 102),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6278,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3488,Z6897,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35515 ok35515)
