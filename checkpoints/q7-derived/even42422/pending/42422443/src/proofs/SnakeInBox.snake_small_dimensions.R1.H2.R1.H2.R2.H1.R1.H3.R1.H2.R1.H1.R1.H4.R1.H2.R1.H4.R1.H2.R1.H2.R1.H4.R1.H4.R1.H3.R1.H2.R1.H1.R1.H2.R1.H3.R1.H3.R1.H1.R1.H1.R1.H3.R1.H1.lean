import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s26263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79173158895632) (lf 57349) (lf 57349)) (node (lf 62126769446929) (lf 1117009267095699540) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357895706) (lf 120952655151116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 1044946171204288524) (lf 1958079) (lf 1958079))) (node (node (lf 1171595) (lf 927820696397660176) (lf 1171595) (lf 1171595)) (node (lf 96718788228421268019740704) (lf 123157516910646) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 942187) (lf 97864320016434) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 945837293393559572) (lf 3162419) (lf 3162419))) (node (node (lf 12013723795) (lf 119852807749656) (lf 12013723795) (lf 12013723795)) (node (lf 51132727140365) (lf 1008926169741606976) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449976939) (lf 1044956066809110620) (lf 7449976939) (lf 7449976939)) (node (lf 3178845) (lf 7231952437086679138354) (lf 3178845) (lf 3178845))) (node (node (lf 1269911) (lf 136347495432220) (lf 1269911) (lf 1269911)) (node (lf 8929206034056095482002) (lf 9150666037728258162766) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681428) (lf 7674728314962298044424) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 13086752792) (lf 1044936276405190712) (lf 13086752792) (lf 13086752792)))) (node (node (node (lf 1597587) (lf 1116985076229275664) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 963865983540740142) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 828743699055116308) (lf 3162371) (lf 3162371))) (node (node (lf 5301739535) (lf 4295196696) (lf 5301739535) (lf 5301739535)) (node (lf 125908377182341) (lf 123151745286202) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 945863680263340100) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 891803993469665318) (lf 3473729) (lf 3473729))) (node (node (lf 116558232961156) (lf 117653516156952) (lf 116558232961156) (lf 116558232961156)) (node (lf 113813078204559) (lf 117661569302606) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314358860) (lf 882780298318807048) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260777) (lf 8117459203021131530290) (lf 3260777) (lf 3260777))) (node (node (lf 6509830161) (lf 136347495530524) (lf 6509830161) (lf 6509830161)) (node (lf 7852433429) (lf 9150593986731289870426) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 1044909888126124040) (lf 16577781943) (lf 16577781943)) (node (lf 107214061666350) (lf 990899677409542212) (lf 107214061666350) (lf 107214061666350)))) (node (node (node (lf 107762072748165) (lf 819734305340571664) (lf 107762072748165) (lf 107762072748165)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105180088500219139439820828) (lf 1004411579695415334) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3490065) (lf 8560090972305744085012) (lf 3490065) (lf 3490065))) (node (node (lf 26939175854093) (lf 123156577386520) (lf 26939175854093) (lf 26939175854093)) (node (lf 1035945575865442498) (lf 1117012562409111610) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986798663) (lf 945864779774967878) (lf 7986798663) (lf 7986798663)) (node (lf 3162443) (lf 101162854842416) (lf 3162443) (lf 3162443))) (node (node (lf 31337759285257) (lf 1080987063388209176) (lf 31337759285257) (lf 31337759285257)) (node (lf 62128917192721) (lf 123159932829786) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 8117233999950018412552) (lf 62129856946225) (lf 62129856946225)) (node (lf 3309941) (lf 8560280139982768406578) (lf 3309941) (lf 3309941))) (node (node (lf 100616656707719) (lf 1008901985317683246) (lf 100616656707719) (lf 100616656707719)) (node (lf 7986667591) (lf 860288693024784392) (lf 7986667591) (lf 7986667591)) (node (lf 140754200477880) (lf 107756703318028) (lf 140754200477880) (lf 140754200477880)) (node (lf 16644595832) (lf 1044946171472969802) (lf 16644595832) (lf 16644595832)))) (node (node (node (lf 1122313) (lf 1116971880478670864) (lf 1122313) (lf 1122313)) (node (lf 1414164371814629402) (lf 1080959576402952238) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 122608834625584) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 882786898073387028) (lf 3490079) (lf 3490079))) (node (node (lf 114358941237384) (lf 100060658843672) (lf 114358941237384) (lf 114358941237384)) (node (lf 981897982089117834) (lf 131948912148544) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621361843598311524) (lf 111057922941002) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3227987) (lf 111058459639856) (lf 3227987) (lf 3227987))) (node (node (lf 10477894764999764770828) (lf 1008901980485435420) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102158438020456222141603906) (lf 1008923970718318668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 74774575710216) (lf 1990771) (lf 1990771)) (node (lf 3473791) (lf 7748542339243313807416) (lf 3473791) (lf 3473791))) (node (node (lf 1044936279962468488) (lf 136350717116480) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272537) (lf 81370235961356) (lf 6510272537) (lf 6510272537)) (node (lf 1056831) (lf 990893079265738764) (lf 1056831) (lf 1056831)) (node (lf 136352529088632) (lf 1044956067077619804) (lf 136352529088632) (lf 136352529088632))))) (node (node (node (node (lf 90119) (lf 79169937702928) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 1008926174573494362) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 127558314950668) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 1044949469739221004) (lf 8658067553) (lf 8658067553))) (node (node (lf 1663115) (lf 8265105194513416765456) (lf 1663115) (lf 1663115)) (node (lf 614467) (lf 963870381587398710) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 891817741928415288) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 1044916484659019796) (lf 3424567) (lf 3424567))) (node (node (lf 14161436819) (lf 8322023448) (lf 14161436819) (lf 14161436819)) (node (lf 59928551661581) (lf 1117024657037197376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 122610311331932) (lf 1958123) (lf 1958123)) (node (lf 3342685) (lf 828760195219259442) (lf 3342685) (lf 3342685))) (node (node (lf 1564823) (lf 14362001436) (lf 1564823) (lf 1564823)) (node (lf 7852433491) (lf 8265123246295321624660) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 891787500258377736) (lf 2023543) (lf 2023543)) (node (lf 116553870237720) (lf 8560199085085080240196) (lf 116553870237720) (lf 116553870237720)))) (node (node (node (lf 1409359877) (lf 95667175669776) (lf 1409359877) (lf 1409359877)) (node (lf 93694038668630720082395158) (lf 95665833590830) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398229021) (lf 1044957719029415956) (lf 51133398229021) (lf 51133398229021)) (node (lf 3285391) (lf 936830091722620948) (lf 3285391) (lf 3285391))) (node (node (lf 9731956875) (lf 123151744991256) (lf 9731956875) (lf 9731956875)) (node (lf 1026937276495052932) (lf 622650) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893029) (lf 1044942878508122180) (lf 893029) (lf 893029)) (node (lf 3178821) (lf 936846584397054000) (lf 3178821) (lf 3178821))) (node (node (lf 3691192343) (lf 136347495530520) (lf 3691192343) (lf 3691192343)) (node (lf 8781650092566125265038) (lf 136353267253326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 945830694041518088) (lf 7449731119) (lf 7449731119)) (node (lf 3244397) (lf 7748542335944778924082) (lf 3244397) (lf 3244397))) (node (node (lf 2392068) (lf 116556554731548) (lf 2392068) (lf 2392068)) (node (lf 121510330785989) (lf 1080987064193646688) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295481) (lf 828743699054886924) (lf 66528440295481) (lf 66528440295481)) (node (lf 548928) (lf 909835983628353606) (lf 548928) (lf 548928)))) (node (node (node (lf 4764852231) (lf 954842291477364752) (lf 4764852231) (lf 4764852231)) (node (lf 35737953558553) (lf 11677958190) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034196186) (lf 990896932522786854) (lf 15034196186) (lf 15034196186)) (node (lf 3293461) (lf 7453313349478921994260) (lf 3293461) (lf 3293461))) (node (node (lf 44533509398541) (lf 95661404307480) (lf 44533509398541) (lf 44533509398541)) (node (lf 8486466157489704943750) (lf 622656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 108864469827654) (lf 15638257863) (lf 15638257863)) (node (lf 3408207) (lf 1044942872669356080) (lf 3408207) (lf 3408207))) (node (node (lf 3825410057) (lf 131949717749784) (lf 3825410057) (lf 3825410057)) (node (lf 12396716473473078771728) (lf 131956428636256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084153393) (lf 747672308155727880) (lf 70926084153393) (lf 70926084153393)) (node (lf 3424633) (lf 7305793459875714990136) (lf 3424633) (lf 3424633))) (node (node (lf 819750800968704134) (lf 12215189558) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211661586583) (lf 945830694914506760) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 115454224236556) (lf 2056315) (lf 2056315)) (node (lf 1008919579315667022) (lf 8560235120479169036368) (lf 1008919579315667022) (lf 1008919579315667022)))) (node (node (node (lf 1188963496369373188) (lf 116557896908816) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564735) (lf 100060658876470) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095471648) (lf 12818677808) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 891794097865015316) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 4295442456) (lf 1204243) (lf 1204243)) (node (lf 59928820162635) (lf 1080977167783411776) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404841) (lf 945870277333106768) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178841) (lf 114356457701424) (lf 3178841) (lf 3178841))) (node (node (lf 10478164982626875768844) (lf 100059853537308) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 102158438020456222074355730) (lf 1008926169741606988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 7748434226463977652232) (lf 8255332403) (lf 8255332403)) (node (lf 878297594512916496) (lf 909828287583830072) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 1925259) (lf 14228455508) (lf 1925259) (lf 1925259)) (node (lf 8120868889) (lf 12818186252) (lf 8120868889) (lf 8120868889)) (node (lf 2105595) (lf 909834881834975244) (lf 2105595) (lf 2105595)) (lf 819734300642705424)))) (node (node (node (node (lf 1106053) (lf 1116971880478375952) (lf 1106053) (lf 1106053)) (node (lf 16308953267) (lf 819750793585803310) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034753) (lf 115456506216460) (lf 8658034753) (lf 8658034753))) (node (node (lf 42333143965709) (lf 9150593946049359642640) (lf 42333143965709) (lf 42333143965709)) (node (lf 1663171) (lf 100063880249398) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 101162855161912) (lf 1892547) (lf 1892547)) (node (lf 3277113) (lf 91266713255974) (lf 3277113) (lf 3277113))) (node (node (lf 46731190542357) (lf 14362001432) (lf 46731190542357) (lf 46731190542357)) (node (lf 43435743043599) (lf 14227767372) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 127550597431391) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473761) (lf 7674728338052042227762) (lf 3473761) (lf 3473761))) (node (node (lf 2214830105) (lf 16643981340) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158341) (lf 1008922873085821012) (lf 64327135158341) (lf 64327135158341)) (node (lf 113038991888536552793096246) (lf 909801899304763400) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 123158389325848) (lf 8117504248913009967172) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 106501) (lf 9150368766067990708240) (lf 106501) (lf 106501)) (node (lf 135802102669491) (lf 963865983540789294) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057741) (lf 122605479559188) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 81371108605972) (lf 3211529) (lf 3211529))) (node (node (lf 11745222795) (lf 95668786282520) (lf 11745222795) (lf 11745222795)) (node (lf 56630687883271) (lf 16107044922) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241477) (lf 107759388057668) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 882806686598234160) (lf 3293509) (lf 3293509))) (node (node (lf 12282159251) (lf 1117005965339246616) (lf 12282159251) (lf 12282159251)) (node (lf 62127843434573) (lf 131955623329876) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 74774575415304) (lf 16175194287) (lf 16175194287)) (node (lf 3375473) (lf 7748569357542543196210) (lf 3375473) (lf 3375473))) (node (node (lf 19596607492) (lf 1117015860944044060) (lf 19596607492) (lf 19596607492)) (node (lf 120960574963908) (lf 122608700391487) (lf 120960574963908) (lf 120960574963908)) (node (lf 8658034793) (lf 936830091722391564) (lf 8658034793) (lf 8658034793)) (node (lf 1597516) (lf 8560280150977884684358) (lf 1597516) (lf 1597516)))) (node (node (node (lf 10134560903) (lf 1116971880478621712) (lf 10134560903) (lf 10134560903)) (node (lf 1405189058732695606) (lf 8265069182209072152622) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 794719) (lf 105014501474342) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 8560117993903508357140) (lf 3391773) (lf 3391773))) (node (node (lf 82209907429028706310520840) (lf 927837185984806936) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 99740291233317385855918146) (lf 14630469696) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 122608835002438) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 990900775847247920) (lf 3178833) (lf 3178833))) (node (node (lf 6107144219) (lf 11274911772) (lf 6107144219) (lf 6107144219)) (node (lf 132506252353681) (lf 16107143280) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 882780298319101960) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375485) (lf 8117450199120411656248) (lf 3375485) (lf 3375485))) (node (node (lf 1035927981531652230) (lf 1376314) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999917328870719638) (lf 1044909887320481800) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 7785021452) (lf 16846315739) (lf 16846315739)) (node (lf 1117009268907638868) (lf 990906274479308880) (lf 1117009268907638868) (lf 1117009268907638868)))) (node (node (node (lf 92918464454789) (lf 131951059927056) (lf 92918464454789) (lf 92918464454789)) (node (lf 516143) (lf 100060658925622) (lf 516143) (lf 516143)) (node (lf 1013431976714698912) (lf 882803388063408178) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162407) (lf 909808496374530068) (lf 3162407) (lf 3162407))) (node (node (lf 5570207763) (lf 131948912001048) (lf 5570207763) (lf 5570207763)) (node (lf 42336231399437) (lf 1008922871206674496) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 114356994695248) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293529) (lf 115455969345584) (lf 3293529) (lf 3293529))) (node (node (lf 221199) (lf 1080963973643681820) (lf 221199) (lf 221199)) (node (lf 133605361361107) (lf 123153624596556) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 801715508247674888) (lf 16846315731) (lf 16846315731)) (node (lf 9664225296) (lf 936849885348102200) (lf 9664225296) (lf 9664225296))) (node (node (lf 91277957943850287122137102) (lf 16107503728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549304248285167640) (lf 107758515421196) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105535) (lf 1044942872669356044) (lf 2105535) (lf 2105535)) (lf 79169937670160)))) (node (node (node (node (lf 1138823) (lf 92368641032208) (lf 1138823) (lf 1138823)) (node (lf 12416606357) (lf 819750798014988334) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 882810540257738772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018097) (lf 127550597431308) (lf 17249018097) (lf 17249018097))) (node (node (lf 1171471) (lf 1116971880747565072) (lf 1171471) (lf 1171471)) (node (lf 11953868503918561476612) (lf 9150666024534118629430) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1089999768121016514) (lf 909834889686761540) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3350935) (lf 801732000922091558) (lf 3350935) (lf 3350935))) (node (node (lf 10182981046450943836164) (lf 16643981336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131405666967755) (lf 16107044940) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 666607512983797768) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162467) (lf 882803390747803698) (lf 3162467) (lf 3162467))) (node (node (lf 2214797329) (lf 117653516156956) (lf 2214797329) (lf 2214797329)) (node (lf 7852499029) (lf 1008923972597448790) (lf 7852499029) (lf 7852499029)) (node (lf 16712130743) (lf 8560280116893024223240) (lf 16712130743) (lf 16712130743)) (node (lf 117660831105052) (lf 8117513256112264724548) (lf 117660831105052) (lf 117660831105052)))) (node (node (node (lf 565253) (lf 7822239221555506102288) (lf 565253) (lf 565253)) (node (lf 135801968418983) (lf 95665833639982) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995575837) (lf 860288695038050342) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178765) (lf 7453286327881157722132) (lf 3178765) (lf 3178765))) (node (node (lf 13892968591) (lf 1376280) (lf 13892968591) (lf 13892968591)) (node (lf 12027736550504384708614) (lf 123151745384506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 122608700784708) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 945857082320945200) (lf 3227975) (lf 3227975))) (node (node (lf 14429905047) (lf 1008923970718318616) (lf 14429905047) (lf 14429905047)) (node (lf 62127843434513) (lf 123159664394326) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 7231790284410349322248) (lf 16040911023) (lf 16040911023)) (node (lf 3539313) (lf 8117513246216660074546) (lf 3539313) (lf 3539313))) (node (node (lf 1324114369164140550) (lf 95668786429998) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 120960574849172) (lf 666607518017028104) (lf 120960574849172) (lf 120960574849172)) (node (lf 136905775456441) (lf 81371645247500) (lf 136905775456441) (lf 136905775456441)) (node (lf 14631329882) (lf 8560235117180634153034) (lf 14631329882) (lf 14631329882)))) (node (node (node (lf 13355835527) (lf 954842291477413904) (lf 13355835527) (lf 13355835527)) (node (lf 16711622839) (lf 8855401021365870575662) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 105015708942384) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7674728321559367811092) (lf 3522845) (lf 3522845))) (node (node (lf 114908697059465) (lf 95665833492504) (lf 114908697059465) (lf 114908697059465)) (node (lf 99740291233317385788735498) (lf 1015872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841)) (node (lf 3293521) (lf 945866977925742640) (lf 3293521) (lf 3293521))) (node (node (lf 14698111115) (lf 123156577386524) (lf 14698111115) (lf 14698111115)) (node (lf 1080987069898670224) (lf 1008922871206674508) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124957392) (lf 945830694041813000) (lf 132507124957392) (lf 132507124957392)) (node (lf 3539325) (lf 7748524324844804292664) (lf 3539325) (lf 3539325))) (node (node (lf 128105521160329) (lf 11274911808) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510272597) (lf 74774039224328) (lf 6510272597) (lf 6510272597)) (node (lf 70926889558125) (lf 882806686598234124) (lf 70926889558125) (lf 70926889558125)) (node (lf 1008926176385433690) (lf 114356994801744) (lf 1008926176385433690) (lf 1008926176385433690)))) (node (node (node (lf 92368641532036) (lf 1116971880478769168) (lf 92368641532036) (lf 92368641532036)) (node (lf 11806208975238511067168) (lf 100063880151094) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 936830093601931284) (lf 3457327) (lf 3457327))) (node (node (lf 10134659219) (lf 5100797976) (lf 10134659219) (lf 10134659219)) (node (lf 51132727140421) (lf 1008923970718318656) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425576) (lf 1044950569250971730) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440987) (lf 120954064437296) (lf 3440987) (lf 3440987))) (node (node (lf 1319067) (lf 524316) (lf 1319067) (lf 1319067)) (node (lf 8929206034056162730178) (lf 7896161339924160348238) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 8117396129536604045320) (lf 68727597867123) (lf 68727597867123)) (node (lf 1116999919636250640) (lf 945857084602859576) (lf 1116999919636250640) (lf 1116999919636250640))) (node (node (lf 1071961176664227982) (lf 11275305036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 111057050353676) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 1044943972181000204) (lf 2023663) (lf 2023663)) (lf 981863889643962384))))) (node (node (node (node (node (lf 90117) (lf 819734300642738192) (lf 90117) (lf 90117)) (node (lf 1369155863667154990) (lf 116559507849300) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510733439179) (lf 122610311200780) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 111057922768908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13624270987) (lf 7896161305839299887120) (lf 13624270987) (lf 13624270987)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 13060808272824844976194) (lf 105015306780722) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3277107) (lf 8560280123490093989908) (lf 3277107) (lf 3277107))) (node (node (lf 14161207443) (lf 123151745286168) (lf 14161207443) (lf 14161207443)) (node (lf 59928820162573) (lf 1117012562409111616) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255283307) (lf 1044957723861254236) (lf 8255283307) (lf 8255283307)) (node (lf 3244381) (lf 7453313365971596410930) (lf 3244381) (lf 3244381))) (node (node (lf 1269903) (lf 622620) (lf 1269903) (lf 1269903)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 882780301003620360) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 1597464) (lf 101162855268408) (lf 1597464) (lf 1597464)))) (node (node (node (lf 873778601320824964) (lf 92368641425424) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772796967) (lf 1008901980485533742) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 990873288258060308) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 882786895388868628) (lf 3187075) (lf 3187075))) (node (node (lf 5301723147) (lf 229400) (lf 5301723147) (lf 5301723147)) (node (lf 125358554259650) (lf 131948912050234) (lf 125358554259650) (lf 125358554259650)) (node (lf 860261) (lf 1004418178778546244) (lf 860261) (lf 860261)) (node (lf 3506497) (lf 936839989743452198) (lf 3506497) (lf 3506497))) (node (node (lf 1237015) (lf 119852807847960) (lf 1237015) (lf 1237015)) (node (lf 8781650092566125297862) (lf 119860592590926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 891787497707765768) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 8560181060790966075442) (lf 3309929) (lf 3309929))) (node (node (lf 6510092321) (lf 8322121756) (lf 6510092321) (lf 6510092321)) (node (lf 64327672045637) (lf 9150666044325327929434) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 74774576201736) (lf 16577650871) (lf 16577650871)) (node (lf 107214598045750) (lf 990899677946413124) (lf 107214598045750) (lf 107214598045750)))) (node (node (node (lf 1105927) (lf 79169132642320) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651826838) (lf 123156980039726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 909832139229970470) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522833) (lf 801722105317441556) (lf 3522833) (lf 3522833))) (node (node (lf 26939175854089) (lf 131952670539800) (lf 26939175854089) (lf 26939175854089)) (node (lf 963883583311200390) (lf 1117015860944044090) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6912794663) (lf 1004418178912763974) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 909834881834975280) (lf 3244363) (lf 3244363))) (node (node (lf 1677893641) (lf 1117015860944044056) (lf 1677893641) (lf 1677893641)) (node (lf 12396716473473078771788) (lf 131956025983066) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695761) (lf 8559955857719852957704) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342709) (lf 990889782341763122) (lf 3342709) (lf 3342709))) (node (node (lf 127005875314855) (lf 1080959579355742254) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839052823) (lf 882810539452432392) (lf 5839052823) (lf 5839052823)) (node (lf 136905708339384) (lf 108856349163532) (lf 136905708339384) (lf 136905708339384)) (node (lf 1597564) (lf 1044946172009840714) (lf 1597564) (lf 1597564)))) (node (node (node (lf 9739988966106397196292) (lf 79173159223312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1414197357364863026) (lf 1116988373421981742) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6510321745) (lf 115461539381296) (lf 6510321745) (lf 6510321745)) (node (lf 3522847) (lf 882786898610257940) (lf 3522847) (lf 3522847))) (node (node (lf 114359947894926) (lf 1008906378532012056) (lf 114359947894926) (lf 114359947894926)) (node (lf 1053955576127045770) (lf 136347495530560) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361844068098150) (lf 122609103372362) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3277139) (lf 945870276460675120) (lf 3277139) (lf 3277139))) (node (node (lf 10478164982626875818004) (lf 1080959575597105180) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102157552558725185994768402) (lf 1080981565829988428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251)) (node (lf 3506559) (lf 8117477220718175928376) (lf 3506559) (lf 3506559))) (node (node (lf 127555698237576) (lf 11275305024) (lf 127555698237576) (lf 127555698237576)) (node (lf 8120885273) (lf 122605478772748) (lf 8120885273) (lf 8120885273)) (node (lf 1007735) (lf 1044936275599491084) (lf 1007735) (lf 1007735)) (node (lf 79166716444688) (lf 1044956067614490716) (lf 79166716444688) (lf 79166716444688))))) (node (node (node (node (lf 155655) (lf 963849490866077712) (lf 155655) (lf 155655)) (node (lf 1378164161762451474) (lf 119858042732634) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 121510733373595) (lf 7248535564) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 114356457701388) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944059559947) (lf 8855401004873196158992) (lf 15944059559947) (lf 15944059559947)) (node (lf 680003) (lf 1008906378532192310) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1004411580903374904) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 1044916485195890708) (lf 3506487) (lf 3506487))) (node (node (lf 7748434236364146507923) (lf 622616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59929625468941) (lf 131949717749824) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250187) (lf 120954064461916) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 828760195756130354) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 14630469660) (lf 1564815) (lf 1564815)) (node (lf 5704933397) (lf 9150566961834990714964) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 891787500795248648) (lf 8121147479) (lf 8121147479)) (node (lf 116561319460888) (lf 909834884116725828) (lf 116561319460888) (lf 116561319460888)))) (node (node (node (lf 73733) (lf 7822203192758487072784) (lf 73733) (lf 73733)) (node (lf 93696104730989123407855638) (lf 11677466670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 81371108990996) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 945837291111579668) (lf 3293443) (lf 3293443))) (node (node (lf 9731956871) (lf 131948911755288) (lf 9731956871) (lf 9731956871)) (node (lf 1026937276495052932) (lf 14227767354) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 1044942872669577284) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 945853783786012720) (lf 3195205) (lf 3195205))) (node (node (lf 5838675991) (lf 8322121752) (lf 5838675991) (lf 5838675991)) (node (lf 8781650092016033906830) (lf 13825441870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 990866690986311688) (lf 16175194347) (lf 16175194347)) (node (lf 3260781) (lf 8117477217419641045042) (lf 3260781) (lf 3260781))) (node (node (lf 2392164) (lf 1008923970718318620) (lf 2392164) (lf 2392164)) (node (lf 121510330785941) (lf 1117015861212676192) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131113) (lf 882786895388639244) (lf 8121131113) (lf 8121131113)) (node (lf 1597504) (lf 936857581929496646) (lf 1597504) (lf 1597504)))) (node (node (node (lf 4764917767) (lf 963849490866323472) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023607) (lf 963865983540887598) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832845012) (lf 1004423674323501094) (lf 14832845012) (lf 14832845012)) (node (lf 3326229) (lf 7674674278363839266836) (lf 3326229) (lf 3326229))) (node (node (lf 26940249612297) (lf 95661806960664) (lf 26940249612297) (lf 26940249612297)) (node (lf 50033081294923) (lf 13825065024) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 108858899685446) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 107759387836464) (lf 3457359) (lf 3457359))) (node (node (lf 84626873552489231146975240) (lf 136347764326424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132506252353743) (lf 136354475212896) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 7674593206973476683784) (lf 62129454063665) (lf 62129454063665)) (node (lf 3449251) (lf 7453367412465659838520) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531660455) (lf 1116992774421282870) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 135804116164759) (lf 1004418174752014344) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 120952453464076) (lf 8389615707) (lf 8389615707)) (node (lf 1117005970372755534) (lf 945870278205522000) (lf 1117005970372755534) (lf 1117005970372755534)))) (node (node (node (lf 1188963496839159814) (lf 117657408552976) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 532543) (lf 1080963973643714614) (lf 532543) (lf 532543)) (node (lf 141302345474257) (lf 7248535600) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260709) (lf 8117477200926966628372) (lf 3260709) (lf 3260709))) (node (node (lf 1543675923) (lf 475160) (lf 1543675923) (lf 1543675923)) (node (lf 44535388921869) (lf 1117005965339246656) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915945) (lf 990906273606893648) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211609) (lf 114356994572336) (lf 3211609) (lf 3211609))) (node (node (lf 270363) (lf 12214255644) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 1117012562409111628) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 8117369107938839773192) (lf 7718199347) (lf 7718199347)) (node (lf 878301992559493136) (lf 8117504242315940200504) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 15704899722) (lf 14362673238) (lf 15704899722) (lf 15704899722)) (node (lf 8120967193) (lf 105015708942348) (lf 8120967193) (lf 8120967193)) (node (lf 2105591) (lf 936856480001851404) (lf 2105591) (lf 2105591)) (lf 79168729710608)))) (node (node (node (node (lf 1138821) (lf 783718703803252752) (lf 1138821) (lf 1138821)) (node (lf 16308920467) (lf 819750794793762862) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 105013292957716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 1044956066809085964) (lf 8657969249) (lf 8657969249))) (node (node (lf 9887797105876965343236) (lf 1008885489690476560) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1728707) (lf 8855392018564662329398) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 122607895478328) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 91267250126886) (lf 3359035) (lf 3359035))) (node (node (lf 83418980732527781374738436) (lf 14630469656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100949364644900102929465358) (lf 14362001484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712141) (lf 127558314983528) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490145) (lf 7748515314347014651954) (lf 3490145) (lf 3490145))) (node (node (lf 2214830097) (lf 1015836) (lf 2214830097) (lf 2214830097)) (node (lf 46734814781461) (lf 9150566962934502342742) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 8560226073697495678984) (lf 16712130803) (lf 16712130803)) (node (lf 131954482479128) (lf 8560226106682844512324) (lf 131954482479128) (lf 131954482479128)))) (node (node (node (lf 4630618117) (lf 783705508321542160) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 1008901980485582894) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555702301) (lf 105014500917286) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260681) (lf 81371645476884) (lf 3260681) (lf 3260681))) (node (node (lf 13892706443) (lf 100066832859160) (lf 13892706443) (lf 13892706443)) (node (lf 12027736550504854511682) (lf 16643981370) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15571132612) (lf 122608700719172) (lf 15571132612) (lf 15571132612)) (node (lf 3342661) (lf 891813885987192880) (lf 3342661) (lf 3342661))) (node (node (lf 14429642899) (lf 1080980466318344216) (lf 14429642899) (lf 14429642899)) (node (lf 44535523155985) (lf 136353669906516) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943823) (lf 666607514862911496) (lf 16040943823) (lf 16040943823)) (node (lf 3457393) (lf 8117504239017405317170) (lf 3457393) (lf 3457393))) (node (node (lf 1368103) (lf 1117024657037197340) (lf 1368103) (lf 1368103)) (node (lf 120960574963860) (lf 122610311200831) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926621024313) (lf 990873288056143884) (lf 70926621024313) (lf 70926621024313)) (node (lf 13826023502) (lf 1044943972986585158) (lf 13826023502) (lf 13826023502)))) (node (node (node (lf 11208302727) (lf 79173159174160) (lf 11208302727) (lf 11208302727)) (node (lf 1405189058262908952) (lf 9150512897748741242926) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778331) (lf 91267250511910) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 828743702544842772) (lf 3440925) (lf 3440925))) (node (node (lf 82209907429036952849072140) (lf 1008901980485435416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 99739700883462732043010058) (lf 15033172032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 936859779543466058) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 108858899480624) (lf 3211601) (lf 3211601))) (node (node (lf 3959644171) (lf 116559507521564) (lf 3959644171) (lf 3959644171)) (node (lf 131956429430990) (lf 16644014200) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419314385) (lf 891787497708060680) (lf 141303419314385) (lf 141303419314385)) (node (lf 3391869) (lf 882806689282687032) (lf 3391869) (lf 3391869))) (node (node (lf 101716168335497) (lf 116559507521594) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553951382) (lf 1044909887320743944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 828760191729549324) (lf 16846250203) (lf 16846250203)) (node (lf 981902379597906006) (lf 990906275016179792) (lf 981902379597906006) (lf 981902379597906006)))) (node (node (node (lf 79174032212100) (lf 136349106503696) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564855) (lf 1008906378532094006) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 882810542271004722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 7748569341049868779540) (lf 3211559) (lf 3211559))) (node (node (lf 5570224147) (lf 136347495383064) (lf 5570224147) (lf 5570224147)) (node (lf 59929625469003) (lf 1080980466318344256) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803241) (lf 990907373118521426) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342681) (lf 115456506216496) (lf 3342681) (lf 3342681))) (node (node (lf 778267) (lf 1116992771199516700) (lf 778267) (lf 778267)) (node (lf 120410819158163) (lf 1117024657037197388) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 7231952413996934955016) (lf 16846315699) (lf 16846315699)) (node (lf 13087408144) (lf 8117513249515194957880) (lf 13087408144) (lf 13087408144))) (node (node (lf 11142328850567594819598) (lf 16644374648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956272664) (lf 122608700391436) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056439) (lf 107759387836428) (lf 2056439) (lf 2056439)) (lf 927820693310210064)))) (node (node (node (node (lf 1204359) (lf 954855489643642896) (lf 1204359) (lf 1204359)) (node (lf 1466517) (lf 95661807058990) (lf 1466517) (lf 1466517)) (node (lf 9224371956382669815962) (lf 882786897200971796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 127551134302220) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140973579) (lf 95660598853656) (lf 1140973579) (lf 1140973579)) (node (lf 11953940561512599404548) (lf 1080963974449463350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 909834883244310596) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 7674674288259443916838) (lf 3375425) (lf 3375425))) (node (node (lf 10182981046451145187332) (lf 1015832) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 114912858300559) (lf 16643981388) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 74770012012552) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195235) (lf 882803391284674610) (lf 3195235) (lf 3195235))) (node (node (lf 4362346521) (lf 119852807847964) (lf 4362346521) (lf 4362346521)) (node (lf 6241820693) (lf 9150666042126304673878) (lf 6241820693) (lf 6241820693)) (node (lf 16577880279) (lf 990866692060708872) (lf 16577880279) (lf 16577880279)) (node (lf 13087653934) (lf 945863681135755332) (lf 13087653934) (lf 13087653934)))) (node (node (node (lf 10000343173) (lf 7896026197850478526480) (lf 10000343173) (lf 10000343173)) (node (lf 135801968320663) (lf 11677564974) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 1004403883113906214) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 7674647256766074994708) (lf 3293453) (lf 3293453))) (node (node (lf 7600842263877932630150) (lf 113260972589080) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 98531217821735768159698950) (lf 136347495530554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 909835982755938374) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 990893079265738800) (lf 3260743) (lf 3260743))) (node (node (lf 963870385950048390) (lf 1080981565829988376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040714415) (lf 7305577260705321746440) (lf 16040714415) (lf 16040714415)) (node (lf 3178869) (lf 8560235103986494619698) (lf 3178869) (lf 3178869))) (node (node (lf 100617059377319) (lf 11678318638) (lf 100617059377319) (lf 100617059377319)) (node (lf 1761367) (lf 860278797419986952) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 1044926379994693644) (lf 141303956185273) (lf 141303956185273)) (node (lf 15033983072) (lf 945866979670638666) (lf 15033983072) (lf 15033983072)))) (node (node (node (lf 11208417415) (lf 963849490866372624) (lf 11208417415) (lf 11208417415)) (node (lf 136901614297257) (lf 9150593962542034059310) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 107764957872176) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 7748515297854340235284) (lf 3359007) (lf 3359007))) (node (node (lf 114909770817673) (lf 100059450884120) (lf 114909770817673) (lf 114909770817673)) (node (lf 129207314800843) (lf 113254932774976) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 1044946171204460618) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342673) (lf 990902974870536240) (lf 3342673) (lf 3342673))) (node (node (lf 119857170497674) (lf 11275304988) (lf 119857170497674) (lf 119857170497674)) (node (lf 131956429430928) (lf 1117009263874179148) (lf 131956429430928) (lf 131956429430928)) (node (lf 140753663541456) (lf 990866690986606600) (lf 140753663541456) (lf 140753663541456)) (node (lf 3359103) (lf 891813888537444408) (lf 3359103) (lf 3359103))) (node (node (lf 101166412513416) (lf 116559507521600) (lf 101166412513416) (lf 101166412513416)) (node (lf 8120885333) (lf 105012488208392) (lf 8120885333) (lf 8120885333)) (node (lf 68727329366109) (lf 909828284765110284) (lf 68727329366109) (lf 68727329366109)) (node (lf 1117012567442522202) (lf 990907374527807570) (lf 1117012567442522202) (lf 1117012567442522202)))) (node (node (node (lf 1006739467) (lf 79173159321616) (lf 1006739467) (lf 1006739467)) (node (lf 11806492703664705568816) (lf 12214435894) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942181) (lf 1004423675128807474) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 936830094138802196) (lf 3506479) (lf 3506479))) (node (node (lf 10403094675) (lf 113254932676632) (lf 10403094675) (lf 10403094675)) (node (lf 59928820162629) (lf 1080981565829988416) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465768) (lf 115461539594322) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473755) (lf 127550597431344) (lf 3473755) (lf 3473755))) (node (node (lf 1319063) (lf 5100797980) (lf 1319063) (lf 1319063)) (node (lf 8043744303020015894674) (lf 9150548944137946316878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306159701) (lf 828737105475076104) (lf 66528306159701) (lf 66528306159701)) (node (lf 107212048400400) (lf 990893080339775544) (lf 107212048400400) (lf 107212048400400))) (node (node (lf 35737416622097) (lf 963886879764824148) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398212635) (lf 122609103093772) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 936859778536783884) (lf 2023647) (lf 2023647)) (lf 1008885487810838544))))) (node (node (node (node (node (lf 155653) (lf 79169132396560) (lf 155653) (lf 155653)) (node (lf 1369155862660497424) (lf 1008923975550238806) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 138003542139091) (lf 127556167467020) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 111058459639820) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269899) (lf 8265096187314162008080) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 97864320278578) (lf 1892581) (lf 1892581)) (node (lf 3326259) (lf 990873289130475540) (lf 3326259) (lf 3326259))) (node (node (lf 12013756563) (lf 131948912050200) (lf 12013756563) (lf 12013756563)) (node (lf 59929625468997) (lf 1117015860944044096) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 120959097733212) (lf 7315742795) (lf 7315742795)) (node (lf 3277149) (lf 7674674294856513683506) (lf 3277149) (lf 3277149))) (node (node (lf 1564827) (lf 13825064988) (lf 1564827) (lf 1564827)) (node (lf 6241820755) (lf 8855401042256591503444) (lf 6241820755) (lf 6241820755)) (node (lf 13724936101522781798484) (lf 7674737322161552801800) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 5100822552) (lf 7674755369545411149892) (lf 5100822552) (lf 5100822552)))) (node (node (node (lf 1089541) (lf 783705503892357136) (lf 1089541) (lf 1089541)) (node (lf 65424767508531) (lf 1080959575597203502) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605909) (lf 1004423673115541524) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 891794094777827348) (lf 3219847) (lf 3219847))) (node (node (lf 5301723143) (lf 5100503064) (lf 5301723143) (lf 5301723143)) (node (lf 116561454579844) (lf 136347495432250) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852630117) (lf 990899676537126980) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 91267250618406) (lf 3522881) (lf 3522881))) (node (node (lf 1677910035) (lf 123151745384472) (lf 1677910035) (lf 1677910035)) (node (lf 8191291231262545068174) (lf 123159127523406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 909801896485683208) (lf 7584211023) (lf 7584211023)) (node (lf 3342697) (lf 891810590539431986) (lf 3342697) (lf 3342697))) (node (node (lf 15100813457) (lf 963886874261880860) (lf 15100813457) (lf 15100813457)) (node (lf 64327672045589) (lf 1117012562677792858) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 81367081844748) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 13087719478) (lf 1044942872938086468) (lf 13087719478) (lf 13087719478)))) (node (node (node (lf 2617319431) (lf 9664151568) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 131953073193006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155924) (lf 945860936248999974) (lf 123160135155924) (lf 123160135155924)) (node (lf 3178773) (lf 7231952420594004721684) (lf 3178773) (lf 3178773))) (node (node (lf 26939175837705) (lf 136350717116440) (lf 26939175837705) (lf 26939175837705)) (node (lf 1035941177349128326) (lf 1117024657037197370) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040927463) (lf 990900776048754758) (lf 16040927463) (lf 16040927463)) (node (lf 3342667) (lf 936856480001851440) (lf 3342667) (lf 3342667))) (node (node (lf 3825410069) (lf 123153624596504) (lf 3825410069) (lf 3825410069)) (node (lf 12396644407632502292496) (lf 136354072559706) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129722695729) (lf 666607518889443336) (lf 62129722695729) (lf 62129722695729)) (node (lf 3252619) (lf 1044932977870307378) (lf 3252619) (lf 3252619))) (node (node (lf 100617059360903) (lf 100066832891958) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426780905495) (lf 891817738707189768) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315186360) (lf 111055640854540) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 116561319460940) (lf 111058459918410) (lf 116561319460940) (lf 116561319460940)))) (node (node (node (lf 9739988966106397196292) (lf 9664299024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11585104751532957909018) (lf 100059853570102) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838173) (lf 120959097602096) (lf 8657838173) (lf 8657838173)) (node (lf 3178789) (lf 8560181044298291658772) (lf 3178789) (lf 3178789))) (node (node (lf 936836693155233928) (lf 1080963973643681816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1053962173196812426) (lf 8322121792) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361844068098148) (lf 111058459811914) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293523) (lf 990906273405468720) (lf 3293523) (lf 3293523))) (node (node (lf 10478164982626875817996) (lf 1116988373152940060) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438002440724053245970) (lf 1117010363385823308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 7453286321284087955464) (lf 7852679219) (lf 7852679219)) (node (lf 3539327) (lf 8560199078488010473528) (lf 3539327) (lf 3539327))) (node (node (lf 1433739) (lf 1376332) (lf 1433739) (lf 1433739)) (node (lf 8120967253) (lf 105014500835340) (lf 8120967253) (lf 8120967253)) (node (lf 1007727) (lf 101162317971468) (lf 1007727) (lf 1007727)) (node (lf 92368640606224) (lf 120954064568412) (lf 92368640606224) (lf 92368640606224))))) (node (node (node (node (lf 155659) (lf 1008885487810871312) (lf 155659) (lf 155659)) (node (lf 1378164162030886930) (lf 123156577615968) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003542139035) (lf 14966161420) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034801) (lf 114356994572300) (lf 8658034801) (lf 8658034801))) (node (node (lf 42333143932939) (lf 9150548910053085855760) (lf 42333143932939) (lf 42333143932939)) (node (lf 1614019) (lf 1080963973643862070) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 105015709368376) (lf 1925351) (lf 1925351)) (node (lf 3178809) (lf 81371645968404) (lf 3178809) (lf 3178809))) (node (node (lf 1220629) (lf 13825064984) (lf 1220629) (lf 1220629)) (node (lf 1695823) (lf 136347764326464) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 122610311397468) (lf 2056427) (lf 2056427)) (node (lf 3375457) (lf 7305793456577180106802) (lf 3375457) (lf 3375457))) (node (node (lf 8191210140627507527822) (lf 15033171996) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132995625029) (lf 8855446078252865290324) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 8560199052099731406856) (lf 8121147447) (lf 8121147447)) (node (lf 117660831105048) (lf 909834884653596740) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 4630585349) (lf 7895990169053459496976) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407757334) (lf 95662612414510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767885) (lf 105013293514772) (lf 53332555767885) (lf 53332555767885)) (node (lf 3326211) (lf 990873288056373268) (lf 3326211) (lf 3326211))) (node (node (lf 11745239183) (lf 136347495137304) (lf 11745239183) (lf 11745239183)) (node (lf 1630279) (lf 14630469690) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 1044957722250641476) (lf 958565) (lf 958565)) (node (lf 3227973) (lf 1044932977064558640) (lf 3227973) (lf 3227973))) (node (node (lf 3691175943) (lf 1008919572671741976) (lf 3691175943) (lf 3691175943)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1044909887320064008) (lf 16175194343) (lf 16175194343)) (node (lf 3342701) (lf 8560199075189475590194) (lf 3342701) (lf 3342701))) (node (node (lf 19596607492) (lf 119855089664028) (lf 19596607492) (lf 19596607492)) (node (lf 117112149942421) (lf 1117024657305698416) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 891794094777597964) (lf 66528306077753) (lf 66528306077753)) (node (lf 136352529055808) (lf 8560235114981610897478) (lf 136352529055808) (lf 136352529055808)))) (node (node (node (lf 4765048839) (lf 1008885487811117072) (lf 4765048839) (lf 4765048839)) (node (lf 66524279136281) (lf 1080959575597350958) (lf 66524279136281) (lf 66524279136281)) (node (lf 15034196180) (lf 1044940128051331110) (lf 15034196180) (lf 15034196180)) (node (lf 3424537) (lf 7748461254658811691028) (lf 3424537) (lf 3424537))) (node (node (lf 44533509398537) (lf 11677319192) (lf 44533509398537) (lf 44533509398537)) (node (lf 58829174317131) (lf 14227767360) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911047) (lf 108864469893190) (lf 16040911047) (lf 16040911047)) (node (lf 3490127) (lf 107759924707376) (lf 3490127) (lf 3490127))) (node (node (lf 1946378251) (lf 11274764316) (lf 1946378251) (lf 1946378251)) (node (lf 123709085573265) (lf 15033401440) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991998988336) (lf 801715503818473480) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3187075) (lf 7674728341350577111096) (lf 3187075) (lf 3187075))) (node (node (lf 1035923583082487942) (lf 100066833432630) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 127550328537100) (lf 8389615675) (lf 8389615675)) (node (lf 963886881576763476) (lf 945870278742392912) (lf 963886881576763476) (lf 963886881576763476)))) (node (node (node (lf 1188963496839159812) (lf 119856431841296) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 516155) (lf 1116992771199549494) (lf 516155) (lf 516155)) (node (lf 123709890896033) (lf 12818743344) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 8560199058696801173524) (lf 3309861) (lf 3309861))) (node (node (lf 1812111379) (lf 5100748824) (lf 1812111379) (lf 1812111379)) (node (lf 51132458688581) (lf 113258019799104) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803301) (lf 1044957723055947856) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227993) (lf 990907372917112880) (lf 3227993) (lf 3227993))) (node (node (lf 270351) (lf 100060658843676) (lf 270351) (lf 270351)) (node (lf 133605092925651) (lf 119855089664076) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 8560090965708674318344) (lf 16577880275) (lf 16577880275)) (node (lf 107212047859728) (lf 8560226100085774745656) (lf 107212047859728) (lf 107212047859728))) (node (node (lf 1433647) (lf 14631108698) (lf 1433647) (lf 1433647)) (node (lf 1549304248956272724) (lf 101161445556236) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105583) (lf 945863679390810124) (lf 2105583) (lf 2105583)) (lf 79169132363792)))) (node (node (node (node (lf 1204357) (lf 92368640933904) (lf 1204357) (lf 1204357)) (node (lf 133053122240658) (lf 8264961095818015064110) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191345281055680184474) (lf 81370236190740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 120953527566348) (lf 8657969217) (lf 8657969217))) (node (node (lf 9887797112474035109892) (lf 9150666003643397701648) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1613893) (lf 9150539923744552026166) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 891820491177246788) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 7231925408891845099558) (lf 3391803) (lf 3391803))) (node (node (lf 10182981046451145187346) (lf 15033171992) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 100949364644900102929432590) (lf 14630469708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478797) (lf 127551134302303) (lf 68726792478797) (lf 68726792478797)) (node (lf 3514795) (lf 8117450195821876772914) (lf 3514795) (lf 3514795))) (node (node (lf 4362346525) (lf 113254932774940) (lf 4362346525) (lf 4362346525)) (node (lf 64327135158293) (lf 8855446079352376918102) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 936823497069035528) (lf 16712130791) (lf 16712130791)) (node (lf 136352529055768) (lf 936856481880997956) (lf 136352529055768) (lf 136352529055768)))) (node (node (node (lf 172037) (lf 819734300911386640) (lf 172037) (lf 172037)) (node (lf 135802102669479) (lf 1080959575597252654) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 860285396503117862) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 7231925398996240449556) (lf 3293449) (lf 3293449))) (node (node (lf 11745222791) (lf 11274764312) (lf 11745222791) (lf 11745222791)) (node (lf 12027664488512300269574) (lf 117653516156986) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 107764958265412) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 909828284765110320) (lf 3162439) (lf 3162439))) (node (node (lf 12282159239) (lf 1117009263874179096) (lf 12282159239) (lf 12282159239)) (node (lf 62128917192783) (lf 14228095060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 8560226096787239862322) (lf 3482023) (lf 3482023))) (node (node (lf 1324087980348203014) (lf 136347764326428) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 117112082825364) (lf 74773166129160) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121032761) (lf 1044916484389896204) (lf 8121032761) (lf 8121032761)) (node (lf 14228676692) (lf 108859436662854) (lf 14228676692) (lf 14228676692)))) (node (node (node (lf 13355786375) (lf 9664200720) (lf 13355786375) (lf 13355786375)) (node (lf 1405189058732695576) (lf 927837189072076846) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778327) (lf 122606687518758) (lf 778327) (lf 778327)) (node (lf 3473693) (lf 828743703081713684) (lf 3473693) (lf 3473693))) (node (node (lf 82209907429036952849072136) (lf 1080959575597105176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 99740291179273090748661770) (lf 16107044928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 108859436351536) (lf 3244369) (lf 3244369))) (node (node (lf 6107389979) (lf 117659019165724) (lf 6107389979) (lf 6107389979)) (node (lf 123159329751184) (lf 1117005965339246668) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153054011731804368) (lf 909801896485978120) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3416479) (lf 882806689819557944) (lf 3416479) (lf 3416479))) (node (node (lf 128105521160359) (lf 11275305018) (lf 128105521160359) (lf 128105521160359)) (node (lf 1108007568553853078) (lf 1044957718224109576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138004951548122) (lf 882803388063301644) (lf 138004951548122) (lf 138004951548122)) (node (lf 1008923977362178134) (lf 1044949470007853136) (lf 1008923977362178134) (lf 1008923977362178134)))) (node (node (node (lf 92368171745412) (lf 9664692240) (lf 92368171745412) (lf 92368171745412)) (node (lf 1564847) (lf 1080963973643763766) (lf 1564847) (lf 1564847)) (node (lf 1153045214564843680) (lf 1004410480989077554) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359023) (lf 8117504222524730900500) (lf 3359023) (lf 3359023))) (node (node (lf 5570256915) (lf 8321974296) (lf 5570256915) (lf 5570256915)) (node (lf 51132458688525) (lf 1117009263874179136) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117024664621465828) (lf 1004423677276291154) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 1044956066809086000) (lf 3359067) (lf 3359067))) (node (node (lf 516111) (lf 5100748828) (lf 516111) (lf 516111)) (node (lf 133605361377491) (lf 131949717749836) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 7674674271766769500168) (lf 16309182643) (lf 16309182643)) (node (lf 954870333050617872) (lf 8560235107285029503032) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 11745419407) (lf 1376380) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 108858027065356) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 107759924707340) (lf 2056431) (lf 2056431)) (lf 954842291477086224)))) (node (node (node (node (lf 1204363) (lf 1008898685172187152) (lf 1204363) (lf 1204363)) (node (lf 1515669) (lf 11677417518) (lf 1515669) (lf 1515669)) (node (lf 1810525) (lf 909808494965243924) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 7785512972) (lf 17248952545) (lf 17248952545))) (node (node (lf 1140973575) (lf 100059182235672) (lf 1140973575) (lf 1140973575)) (node (lf 11953940565910645915652) (lf 1116992771468492854) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 7674728331454972461094) (lf 3408193) (lf 3408193))) (node (node (lf 14295408787) (lf 113254932774936) (lf 14295408787) (lf 14295408787)) (node (lf 131405666967751) (lf 1015884) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408012) (lf 801715503818178568) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178857) (lf 7674737345251296985138) (lf 3178857) (lf 3178857))) (node (node (lf 6509830169) (lf 123151745384476) (lf 6509830169) (lf 6509830169)) (node (lf 7852433477) (lf 1080981566635507798) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 990866692597579784) (lf 16577880247) (lf 16577880247)) (node (lf 1008913530592428078) (lf 945863681672626244) (lf 1008913530592428078) (lf 1008913530592428078)))) (node (node (node (lf 13221568645) (lf 8264961079325340647440) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 113261375242286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 882810541465698342) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375377) (lf 7748434233061047418900) (lf 3375377) (lf 3375377))) (node (node (lf 1187857) (lf 116559507521560) (lf 1187857) (lf 1187857)) (node (lf 127008023109831) (lf 1008919572671742010) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1004417079401119814) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 1044936275599491120) (lf 3293511) (lf 3293511))) (node (node (lf 1677910037) (lf 1117010363385823256) (lf 1677910037) (lf 1677910037)) (node (lf 53331750395921) (lf 136353804124246) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855513644349823500462) (lf 7453151213295266594824) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195253) (lf 945853785531105330) (lf 3195253) (lf 3195253))) (node (node (lf 96218610196615) (lf 95668786528302) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839151175) (lf 1004393985495842824) (lf 5839151175) (lf 5839151175)) (node (lf 140754200477928) (lf 97859890708492) (lf 140754200477928) (lf 140754200477928)) (node (lf 16107044931) (lf 8560280153176907939914) (lf 16107044931) (lf 16107044931)))) (node (node (node (lf 13355901063) (lf 1008885487811166224) (lf 13355901063) (lf 13355901063)) (node (lf 16711622825) (lf 1008901982364893230) (lf 16711622825) (lf 16711622825)) (node (lf 1827031) (lf 107758515421232) (lf 1827031) (lf 1827031)) (node (lf 3408159) (lf 8117450179329202356244) (lf 3408159) (lf 3408159))) (node (node (lf 87970662170760) (lf 100059853537304) (lf 87970662170760) (lf 87970662170760)) (node (lf 120410416439435) (lf 117653516156992) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 1044957722653294666) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162451) (lf 1044946171204288560) (lf 3162451) (lf 3162451))) (node (node (lf 15944730714125) (lf 95661806960668) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728595) (lf 116556554731596) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 1044909887320358920) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3383707) (lf 891813889074315320) (lf 3383707) (lf 3383707))) (node (node (lf 127555698237606) (lf 123156577386560) (lf 127555698237606) (lf 127555698237606)) (node (lf 5839167513) (lf 74774576095240) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227619420) (lf 936849882931986444) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 1117015865977405536) (lf 1044950569519480914) (lf 1117015865977405536) (lf 1117015865977405536)))) (node (node (node (lf 1812045835) (lf 8265069165716397735952) (lf 1812045835) (lf 1812045835)) (node (lf 11806492703664705568800) (lf 116560447045686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647)) (node (lf 3211569) (lf 8117513229723985657876) (lf 3211569) (lf 3211569))) (node (node (lf 12013707411) (lf 116553870213144) (lf 12013707411) (lf 12013707411)) (node (lf 44535388872717) (lf 1117010363385823296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449384) (lf 115455969452114) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490139) (lf 127551134302256) (lf 3490139) (lf 3490139))) (node (node (lf 1319055) (lf 123151745286172) (lf 1319055) (lf 1319055)) (node (lf 8929188018558074372242) (lf 963883578277150798) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 828737106011947016) (lf 68727597867093) (lf 68727597867093)) (node (lf 107214597963800) (lf 990893080876646456) (lf 107214597963800) (lf 107214597963800))) (node (node (lf 62126769446959) (lf 1008922876038611028) (lf 62126769446959) (lf 62126769446959)) (node (lf 104575551798932480008470554) (lf 114355585286156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 945866977925742604) (lf 2023615) (lf 2023615)) (lf 1080943082922508304))))) (node (node (node (node (node (lf 548869) (lf 9663905808) (lf 548869) (lf 548869)) (node (lf 1369155863667154960) (lf 117659019477078) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510733439131) (lf 127550328922124) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 990906273405468684) (lf 8658067569) (lf 8658067569))) (node (node (lf 13624369291) (lf 8855391997673941401616) (lf 13624369291) (lf 13624369291)) (node (lf 581699) (lf 12214829110) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 882810542673657912) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 990873289667346452) (lf 3359031) (lf 3359031))) (node (node (lf 14161240211) (lf 136347495432216) (lf 14161240211) (lf 14161240211)) (node (lf 51132458639373) (lf 123153624596544) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 120953527591004) (lf 16040943819) (lf 16040943819)) (node (lf 3293533) (lf 7748461271151486107698) (lf 3293533) (lf 3293533))) (node (node (lf 1237135) (lf 14227767324) (lf 1237135) (lf 1237135)) (node (lf 5704933445) (lf 9150548947436481200212) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250566740) (lf 8560181037701221892104) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 113262784528408) (lf 8117477227315245695044) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 872488965) (lf 783705504295010320) (lf 872488965) (lf 872488965)) (node (lf 65424633258007) (lf 1116988373153038382) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605901) (lf 1044916484390510612) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260675) (lf 909808493555744788) (lf 3260675) (lf 3260675))) (node (node (lf 5301985295) (lf 116553869918232) (lf 5301985295) (lf 5301985295)) (node (lf 125357547602052) (lf 8322023482) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1004423676336767044) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 882803388063301680) (lf 3547567) (lf 3547567))) (node (node (lf 1677910023) (lf 131948912148504) (lf 1677910023) (lf 1677910023)) (node (lf 8781650092566125297806) (lf 131955220676686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 936823494652559368) (lf 7584210991) (lf 7584210991)) (node (lf 3178861) (lf 7674755359649806499890) (lf 3178861) (lf 3178861))) (node (node (lf 15033704592) (lf 1008922871206674460) (lf 15033704592) (lf 15033704592)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 801722100888010764) (lf 2039929) (lf 2039929)) (node (lf 1116999922186387510) (lf 107759925035076) (lf 1116999922186387510) (lf 1116999922186387510)))) (node (node (node (lf 4764803079) (lf 927820693310488592) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 123160135155924) (lf 1004418176765280294) (lf 123160135155924) (lf 123160135155924)) (node (lf 3277077) (lf 7305739396888977145876) (lf 3277077) (lf 3277077))) (node (node (lf 44531361882121) (lf 11275304984) (lf 44531361882121) (lf 44531361882121)) (node (lf 1035945575395639430) (lf 136347764326458) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1004423676470984774) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 990899676335603760) (lf 3359055) (lf 3359055))) (node (node (lf 2214797321) (lf 1117024657037197336) (lf 2214797321) (lf 2214797321)) (node (lf 12396716465226540220432) (lf 14630748250) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722499121) (lf 666607519426314248) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342711) (lf 97864320385074) (lf 3342711) (lf 3342711))) (node (node (lf 127005875364007) (lf 100066832941110) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804116164807) (lf 1004411577682149384) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200363192) (lf 114354578391052) (lf 140754200363192) (lf 140754200363192)) (node (lf 117660831105100) (lf 8117513262709334491216) (lf 117660831105100) (lf 117660831105100)))) (node (node (node (lf 1188959098322862084) (lf 113259361976336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1414197357364863002) (lf 12214288438) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 6510321697) (lf 127556167467056) (lf 6510321697) (lf 6510321697)) (node (lf 3195173) (lf 891794097328144404) (lf 3195173) (lf 3195173))) (node (node (lf 114359947894920) (lf 100063880069144) (lf 114359947894920) (lf 114359947894920)) (node (lf 44535388921925) (lf 1008919572671742016) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 122609103437898) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342675) (lf 1044949469739221040) (lf 3342675) (lf 3342675))) (node (node (lf 10478164980977407000588) (lf 95665833492508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102158438020455122562727954) (lf 117656066375756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 7674647250169005228040) (lf 7986896947) (lf 7986896947)) (node (lf 107212047581200) (lf 909828287046959160) (lf 107212047581200) (lf 107212047581200))) (node (node (lf 1925295) (lf 13825802318) (lf 1925295) (lf 1925295)) (node (lf 6510256153) (lf 122606686879756) (lf 6510256153) (lf 6510256153)) (node (lf 115457138689183988937637950) (lf 101162854842380) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (node (lf 783705503086870544) (lf 127551134335080) (lf 783705503086870544) (lf 783705503086870544))))) (node (node (node (node (lf 9518817189505810874372) (lf 1080943082922541072) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12282388627) (lf 131952670638192) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 7785406476) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 1044950569250865164) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944059559941) (lf 963849493416689680) (lf 15944059559941) (lf 15944059559941)) (node (lf 1630403) (lf 1116992771199696950) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 101162318291000) (lf 1990887) (lf 1990887)) (node (lf 3211577) (lf 990883183661023270) (lf 3211577) (lf 3211577))) (node (node (lf 15944596496389) (lf 14227767320) (lf 15944596496389) (lf 15944596496389)) (node (lf 61028197556295) (lf 13825065036) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925323) (lf 127556167499880) (lf 1925323) (lf 1925323)) (node (lf 3408225) (lf 7453367409167124955186) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 16107044892) (lf 1318945) (lf 1318945)) (node (lf 64327672045651) (lf 9150593983432754987092) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 909801898767892488) (lf 7986667575) (lf 7986667575)) (node (lf 119859854393368) (lf 7748569367438147846212) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 1409392645) (lf 8264925050528321617936) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 954858784151830574) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 81371645861908) (lf 53332555767837) (lf 53332555767837)) (node (lf 3178761) (lf 1044916484390125588) (lf 3178761) (lf 3178761))) (node (node (lf 13892722831) (lf 8321728536) (lf 13892722831) (lf 13892722831)) (node (lf 47834057990151) (lf 15033172026) (lf 47834057990151) (lf 47834057990151)) (node (lf 827461) (lf 107764958199876) (lf 827461) (lf 827461)) (node (lf 3260741) (lf 97864319909936) (lf 3260741) (lf 3260741))) (node (node (lf 5838921751) (lf 1080977167783411736) (lf 5838921751) (lf 5838921751)) (node (lf 53331750412365) (lf 123159530176596) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 74774038544392) (lf 16175194319) (lf 16175194319)) (node (lf 3285391) (lf 909824989048946738) (lf 3285391) (lf 3285391))) (node (node (lf 19596607492) (lf 1080987063388209180) (lf 19596607492) (lf 19596607492)) (node (lf 121510330671253) (lf 105014501302310) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131065) (lf 909808493555515404) (lf 8121131065) (lf 8121131065)) (node (lf 13087244352) (lf 945864780647383110) (lf 13087244352) (lf 13087244352)))) (node (node (node (lf 9597689991) (lf 1080943082922786832) (lf 9597689991) (lf 9597689991)) (node (lf 66524816023577) (lf 1116988373153185838) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 105014501408806) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 8117396136133673811988) (lf 3375389) (lf 3375389))) (node (node (lf 82208726765350394861289480) (lf 95662612267032) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 58829979639883) (lf 14362001472) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 108859436556358) (lf 16040911015) (lf 16040911015)) (node (lf 3539279) (lf 945864778902454320) (lf 3539279) (lf 3539279))) (node (node (lf 3959660571) (lf 1376284) (lf 3959660571) (lf 3959660571)) (node (lf 132505178595473) (lf 136355548954736) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991730552880) (lf 828737101985349640) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3219847) (lf 7748515317645549535288) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981128999046) (lf 11274813498) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 7248150540) (lf 8255135803) (lf 8255135803)) (node (lf 1008922877850550356) (lf 8560280156475442823248) (lf 1008922877850550356) (lf 1008922877850550356)))) (node (node (node (lf 92918464454791) (lf 123154966773776) (lf 92918464454791) (lf 92918464454791)) (node (lf 516151) (lf 12214337590) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 7785406512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 909808495837659156) (lf 3326245) (lf 3326245))) (node (node (lf 3422724115) (lf 116553870163992) (lf 3422724115) (lf 3422724115)) (node (lf 59928551710789) (lf 963886874261880896) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 114356457824336) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277145) (lf 1044950569250865200) (lf 3277145) (lf 3277145))) (node (node (lf 778273) (lf 1008906378532012060) (lf 778273) (lf 778273)) (node (lf 118211795902611) (lf 1117015860944044108) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 801715507710803976) (lf 16577880243) (lf 16577880243)) (node (lf 107212047908880) (lf 936849884811231288) (lf 107212047908880) (lf 107212047908880))) (node (node (lf 11142328850567662002190) (lf 15033761888) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1549291054145634328) (lf 107764957872140) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105567) (lf 990899676335603724) (lf 2105567) (lf 2105567)) (lf 9663873040)))) (node (node (node (node (lf 1597573) (lf 11275468816) (lf 1597573) (lf 1597573)) (node (lf 1515699) (lf 9150404811357684154414) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 801722101760671764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 120954064437260) (lf 8657838145) (lf 8657838145))) (node (node (lf 9887797112474236461060) (lf 1080943083728535568) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11953940565911115702338) (lf 9150593966940080570422) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 1004411581708681284) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 7748434242956652068902) (lf 3506491) (lf 3506491))) (node (node (lf 10182981044251920580612) (lf 16107044888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 114912858300615) (lf 15033172044) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 7785513055) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 8560172053591711318066) (lf 3539297) (lf 3539297))) (node (node (lf 6509830173) (lf 116553870311452) (lf 6509830173) (lf 6509830173)) (node (lf 6241820741) (lf 9150593984532266614870) (lf 6241820741) (lf 6241820741)) (node (lf 16712130775) (lf 8560235080896750436360) (lf 16712130775) (lf 16712130775)) (node (lf 1597468) (lf 936856482417868868) (lf 1597468) (lf 1597468)))) (node (node (node (lf 4630683653) (lf 819734301314039824) (lf 4630683653) (lf 4630683653)) (node (lf 100617327796375) (lf 1116988373153087534) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 1004400584578973734) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326217) (lf 7305712375291212873748) (lf 3326217) (lf 3326217))) (node (node (lf 13892706439) (lf 11274813464) (lf 13892706439) (lf 13892706439)) (node (lf 12027736546106338197510) (lf 119852807847994) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 107759924928580) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 936849882931986480) (lf 3211591) (lf 3211591))) (node (node (lf 14429642887) (lf 116556554731544) (lf 14429642887) (lf 14429642887)) (node (lf 53331750412305) (lf 119861129461846) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055)) (node (lf 3506545) (lf 936846586813218866) (lf 3506545) (lf 3506545))) (node (node (lf 1324114368627269638) (lf 95668786380846) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 990909030104334484) (lf 860268901815189512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 81371108376588) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 14362894422) (lf 936859780415881290) (lf 14362894422) (lf 14362894422)))) (node (node (node (lf 11208351879) (lf 927820693310537744) (lf 11208351879) (lf 11208351879)) (node (lf 12416639145) (lf 8855392014166615818286) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 105015306240048) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 7453367392674450538516) (lf 3490077) (lf 3490077))) (node (node (lf 82209907429036952849055752) (lf 1116988373152940056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 99740291233316286277107722) (lf 16643981376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9076870068535266164902) (lf 990902975072010314) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 936859778536783920) (lf 3260753) (lf 3260753))) (node (node (lf 14698111123) (lf 119858042454044) (lf 14698111123) (lf 14698111123)) (node (lf 131955422773392) (lf 963886874261880908) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663541480) (lf 936823494652854280) (lf 140753663541480) (lf 140753663541480)) (node (lf 3506557) (lf 7674737348549831868472) (lf 3506557) (lf 3506557))) (node (node (lf 128104447402121) (lf 1376320) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798001593970114710) (lf 105012488142856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 97864319909900) (lf 68727732084845) (lf 68727732084845)) (node (lf 117660831416406) (lf 1044949470544724048) (lf 117660831416406) (lf 117660831416406)))) (node (node (node (lf 92368641532038) (lf 981863889644388368) (lf 92368641532038) (lf 92368641532038)) (node (lf 70922862534705) (lf 1116992771199598646) (lf 70922862534705) (lf 70922862534705)) (node (lf 843877) (lf 891817741525762098) (lf 843877) (lf 843877)) (node (lf 3408175) (lf 8560226080294565445652) (lf 3408175) (lf 3408175))) (node (node (lf 5570453523) (lf 524312) (lf 5570453523) (lf 5570453523)) (node (lf 59928551710733) (lf 116556554731584) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110461608) (lf 1044950575089516626) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391835) (lf 120953527566384) (lf 3391835) (lf 3391835))) (node (node (lf 86441664369572614215221262) (lf 136347495383068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605092909203) (lf 136347764326476) (lf 133605092909203) (lf 133605092909203)) (node (lf 1126035163082014898) (lf 7748461248061741924360) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 1008913528579162128) (lf 945857084065988664) (lf 1008913528579162128) (lf 1008913528579162128))) (node (node (lf 16040452263) (lf 131952670539852) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278219) (lf 122608834625548) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 909835981346619404) (lf 2056383) (lf 2056383)) (lf 963849490866044944)))) (node (node (node (node (lf 1597579) (lf 1080956279210246160) (lf 1597579) (lf 1597579)) (node (lf 12349489300) (lf 954858784151781422) (lf 12349489300) (lf 12349489300)) (node (lf 53332555817037) (lf 1004413777510744084) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303889133792) (lf 747678909788897300) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 3154255887) (lf 3892543512) (lf 3154255887) (lf 3154255887)) (node (lf 97926681115943859833552900) (lf 524346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 936856481008582724) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 7674737338654227218470) (lf 3440961) (lf 3440961))) (node (node (lf 14295408773) (lf 116553870311448) (lf 14295408773) (lf 14295408773)) (node (lf 131405532717255) (lf 116562057658446) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590604) (lf 828737101985054728) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211625) (lf 7748524321546269409330) (lf 3211625) (lf 3211625))) (node (node (lf 4362346513) (lf 131948912148508) (lf 4362346513) (lf 4362346513)) (node (lf 5704818709) (lf 1117010363654537302) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 1044909887589253128) (lf 16577781975) (lf 16577781975)) (node (lf 1116999921649516590) (lf 8560280149878373056580) (lf 1116999921649516590) (lf 1116999921649516590)))) (node (node (node (lf 13221666949) (lf 9150404794865009737744) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121531399715726983244) (lf 1004410480183771174) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3457297) (lf 8117369114535909539860) (lf 3457297) (lf 3457297))) (node (node (lf 9346855575561) (lf 117659019165720) (lf 9346855575561) (lf 9346855575561)) (node (lf 118211393151111) (lf 1008922871206674490) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927751) (lf 945864786217418822) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 101162317971504) (lf 3342663) (lf 3342663))) (node (node (lf 1677910025) (lf 1117012562409111576) (lf 1677910025) (lf 1677910025)) (node (lf 62127843418129) (lf 14362312790) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 7674512142180183867400) (lf 1974385) (lf 1974385)) (node (lf 3277173) (lf 945853786067976242) (lf 3277173) (lf 3277173))) (node (node (lf 127005338443943) (lf 954858789789138990) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839151127) (lf 105012487651336) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 101158828245004) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 16107724912) (lf 990902975944425546) (lf 16107724912) (lf 16107724912)))) (node (node (node (lf 13356032135) (lf 1080943082922835984) (lf 13356032135) (lf 13356032135)) (node (lf 136351858475176) (lf 9150666020136072118318) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 108864469516336) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 8560172037099036901396) (lf 3440927) (lf 3440927))) (node (node (lf 936836693155233928) (lf 12214255640) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1053962173398212802) (lf 123151745384512) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1621357445551800420) (lf 111063493083210) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195219) (lf 111057922768944) (lf 3195219) (lf 3195219))) (node (node (lf 51129237020685) (lf 11677319196) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 981902372551442508) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663492304) (lf 74774038839304) (lf 140753663492304) (lf 140753663492304)) (node (lf 3408255) (lf 7674755362948341383224) (lf 3408255) (lf 3408255))) (node (node (lf 127554691580040) (lf 131952670539840) (lf 127554691580040) (lf 127554691580040)) (node (lf 8120967255) (lf 122604674252808) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025499227553884) (lf 945857082320945164) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 1117024662070427760) (lf 115456506429522) (lf 1117024662070427760) (lf 1117024662070427760)))) (node (node (node (lf 5033271307) (lf 9150512881256066826256) (lf 5033271307) (lf 5033271307)) (node (lf 11806492703664705503264) (lf 117659958689846) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 942183) (lf 105015306715186) (lf 942183) (lf 942183)) (node (lf 3244337) (lf 945837292856688660) (lf 3244337) (lf 3244337))) (node (node (lf 14161191059) (lf 117653516058648) (lf 14161191059) (lf 14161191059)) (node (lf 59929625501773) (lf 117656066375744) (lf 59929625501773) (lf 59929625501773)) (node (lf 1925227) (lf 122609640308818) (lf 1925227) (lf 1925227)) (node (lf 3539291) (lf 7785513008) (lf 3539291) (lf 3539291))) (node (node (lf 1564833) (lf 131948912050204) (lf 1564833) (lf 1564833)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 7453367386077380771848) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 13086703640) (lf 1044936275868319800) (lf 13086703640) (lf 13086703640))) (node (node (lf 62125695688721) (lf 1080980470076670036) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 115455096930316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 990902974870536204) (lf 1958111) (lf 1958111)) (lf 1116971880478343184))))))
set_option maxRecDepth 524288 in
private def p26263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe397873e8e0b1cbc38246ef8e5e1bba348c72f0d211c0e3a287028dab1d1436a467f8e8a19fa375c74f0dd51b4e3a786d28d1f1d3c347467d8e9e19f2330c74d0cc118863a686208dbb1d3436e45e78ec2179a3a3c7650bcd1c6e3af85e68e331d8c2f346638eb6179a2c8c7470b21120e38d84828cc31c6424141778cc205da32fc66302ed196e32f81768c5b196c0bb400f8c5a003a315c62b001d189e313800e8c43188400750c7894a06c2862c03f075e0aaa130c26d04c10996136826484cf09b413343ff88a60ffa18ac45706290b4e14482d285af0a2416b42d185120b421b3c28b06cd3fb61cf8fec85530a3415450a38526428a398c4d50e61419e2ba9066a18712a481e5055850e4152153c28d054d0dc622d837080f309d403c432b88be0caa209c45b08250a9614682a485570a3415542a3851a0a8a170c29105c10b7e14882de864b117c192432388be0c8a194c45f065108fe139823e848709cc121424584e609121bcc29306f10e06149838086f70a4c1bd42c7851e0b1a1ebc45d07ad0f5622e83d487a711741e9423d84e608f2120c27304810b2614782c8858b0a3c16242c1851e0b02161c28f05850b8e14882e285cb0a44172437f85260dfa1e7c45d079d0f4622e83d088e71164239441b88b6106a20bc45b082d105622d84148833116c20c447188b211c2237c45908dd42de14790b6a13f0a4c84f502b88ba40aa81cc27320711d2e39d85828c9b1d2c326465d8cba05da344c74b0d1142f685e8582a18314c42ab50bf8b060a7485ec6b10e8142ee3248740a173134c26585bea16f017c26a82c8a16b02d40588022853b0a1414e50b387120e841ce8e5aa163275c45c8249139142be13a80ad00f142b60ca814f02c542ae054818c8e2f065c38b81630cb31a9c32c42a9807a0aa2854c4cb09f124e61f483e507b624e24e3c52d0a5612623a4c74b0e9122ce4e388b7049622ca4e3c24f049a271a702c2ef061238124e5ce6307163e72462c9cb1189429e149828d0769429649480910ffd2786148850f0931272e4f082491395428e07f837ea143014c0e7509f88b611741bc509d89a6133c301509b83fe28da1bec29301fe0df284cc29306f918d63858634a12f132c0e55095813e07c20fcc27503f1424e25084e08a6b14e429a8498a1230f8c1f08b4aa11b05240a18da89bff37fc8468def05de3852846cdff211a0bb46f9508f89420a72846c2f31bff380c6ff83051bd1422e1f19089948e2b5c0fd8872a10f421c6a780c71b7d421e06480cd1a3d421671081431a9d420e2f985e90b89420617a82f11f4141fe01984a7894e0a7a358c70b0d6141f60788035072a40b483dc647022d192638586488dc712b40d7c6e30e5e19ac0d7464b8d32192a83cc48d091e175283bc48709121752803c4d5200d0c9e22c834d015e0c9a83ac0ad01c541ce305827ca0e30a1417d84a7053541be01581b0a0db16e42dd86028d03050c1d0811681cf1d3434040e181ce05f407040df815e037a835c4ad09523e9a834d0691f2a12ac7ec5069894a129c7cb506782120e02115c26f0455419631886aaa0bb0f641f0891e9f6f00b414d4731845e401a33ac75d0ce9194638787550ca11b1e2a787310d8d3e1605680e49bf737ec7ca905d1f0937ee6fd82f105de382a6fdcfb7061237ea831c50b05be174424c506182e2034a82fc1510801417617b82ef1bd5408622f80b920410dc62e88371082d416e82d8f95060e382a82dc305061637aa703ce071fa20c247c850598d461c4e38a8712854f00fc1535057894606ba82ac4c3009a0ae2829c08520a312340f5504f835a4136033904b8cce18c63a78630a09314c42ad504787ea112a822c665035d171e1ae83b08b87171c2f585c2a0830c0c82050438e5219a2820c0c70a860d1a81fc0270606031c04943a58bb60e942c2503d806206c281dc5050a351ca63a28728a073168c09c82408d831b043a686a8a06f14fc1ab50358d821d343325033803e004c1535031806612bc0d6502f872a03c408c502d895a06c2815c5a302720f4a814c1190c8f19ac39786468c731b043a68638812f057c1858096a04f14bc2ad455f82fa05ec0fc85f9048501e629881f880ef01e4008807688eb116423a45218522409a119c4cb03aa08cc28ec05b039d11e629084790a3915662ac85ed0abd409e287808905c540960a485af0ffd408e23e84de81f703ec07c818ca04314ec193501f851a0c5c153848705c5405e22f853b0655001e0038003202d407622f83268d7b1c2c35e47318eba1cc235ac74d0d81188e31186b48d1b1a3412946298c521b8a80dc00700021c7e25d82b68c4b189438f46838c521a0a35bc6250d6d40662d58dd0a02f141416a50158b561382361c6c30e8a1b82339c74f0ce5404e14684b1054d404614682a68ce31d34338500f8e2218fe39a863ea01b04cc09b8022a01704d40988022a013027c0fd80d4a00f017c0e750058d261d743a8427f84d609fa801c06f00e2008a800c3e707ca0f6449e4fff8a96151c7bf4ffd92522dbc1f08b649ff73fec7b383091e953fee17b82f11ea53fe60fe820110493fde58b834110c93fd65a4833d10e13fce19d833116493fc602b805b03193fbe0fe820110613fb61c383971cf90a66142839f05313fae0158035006234627f4c1a304f9) (q (ReplayFast.packedGroup 6 0x93448451c1a36a430c8db90d48a331ca428c51b786160c246248c3d096246da8dfcb09049a29d285dd0bb022d46f608b90bb0b0546ee5f2818b02fe2eec06e80c5102946e624e85450a3546de18490c5187946d613a84ff0a0a07ac0448c42a36712ec02382b8a36300d408b8647035946be2f885fd0b89424e25d9092a35b132416351ab8ad603dc1b251a98be217f42e051a7836246962c191a38e5e19aa8d0c03d2021467e2b28582a33b12c415441c984e609d402981c8918b0d3c462519b84da17343315199852e43d40d65197891e0b141bb83d68ae7186427985568adf15cc2b751958b9a177a8c9c1e50045464601a81a882cb02440c98164a31f07e40f381bf093146362f583d48d0706941a88682a317060420d5117814e445a8c4c5eb0bf2155a8c3c0692097412c0d651858c3617028c1c0a90156008a865d0cb05010536046814d02c946060a782658b9a09928bfc5a1048945f621a8164a2f710f487251798d2a1c6a8bbc4af053945d68058023041e09028b9d00d07a945c624384f4a2df0934094858d04593dfe8b78f7f0b5e3f9a8b7c5ab0b6a3e0a874c14f0b9a43a28b6c9152123424459c49a9935224628b5c26d0b9a1494331516982720f5a8b3cfbf167a0fac4884fbf87be0f8448c4f879bfe1d6c7c383091f7d041e0838103031926b62188433083e26b28b2c03d00e9458e1b583ce915f22bc2188435114922be4958433115d45861f38b3293530f94487442d886210cc21689a8a2bf04a40958a88a2bb004c00c8074a2b7182c2e5842721fd456629d80b90651455e133915304fd455613391538d2a1a72864c1a321914546197833d10cd418619d8b1a8c87190c4488895067621e2321c643067a0d045b94643974e0cfc5b744fd8326181c048864289f713ec24284fca01f064c320865720c1194e0488193067a441480780d28c9b02d40e281f882970dac1e940c3829e09b40c980c302c20304062865b0c9a052a061c6530c9e193431680c30295453e02281b8a27714ec89d514d830e09128a5c5cb0bbd452689a8162a28f451c4d8843d16dd451e21a84311341451601d8072a28704c411e47118d961c428a0c13907a944fe050809f14a51c3e304870ea27b42d40fc513b817207e2367c65f0d9d44e60ab818ca26f018406a51358cae1a5a872c14f0b9a43940b2513384da1a4c31682650246082412046998d321a5a898c1bb03f2061c121512f86d640aa0a9c09502a6099a896c03b1c0e008a895c03d05490ffe34c81510b9605dc1df83fea12b068c84a44018d321002894c27f224f0594892c6570d45448e05080d2a24343d414e46438a2e190a341c61d08e9049e093812504161a0c313511f8dee1b2288ec2f11d95446e2cd8602a2330b2c88bc529062515be2b78602a22b14a40f7511389c244463128666a21f015403950458c424112321c09f0a4e190a886c14f02c9442e305827ea213064c8759104a20f027c0fd80d2a20b10d43048468a207053c2e68266a203182c87fc27f21fb177c87dc73f0d3943e60dd8243030e01e287bc17104cd438e22e90e2a1eb19bc359463d8cea18f2879c5cf05961002878d00b048543be0538314a1db106c20c836b089943ae2e6814f0e1a43a63498266a1cf07ec04f827f2196034a86cc5170c0e10f40a885cb0596177c86c8400a1cb177c3acc6590eb119560b2865501a51c3e3878468a0c341840b250e38b46180a870c4cb0399437e2928312a1bb135416350db82a210ac2e58400a1b31a643ab50d78952430c86ad0430a3d434e0888162a1a317e41ea50cf832a433630a827ea197190435150c98c2e09fa84ac61704fe416682c84688e671ccc2a7508f85f63702328c1650ca211a2840c6a30606195c0b247398d4a1ce283fc1a508e541ce1ce8eb0a0c7069423a47378e261cda82fc4c909f1416e6a8839d1ac1413e25882a28cab18fc32a50098c521aba7f4c5cb07fd1c3e2ef873f0e1d3ede316870c9c0f013c028818c939705dc38c464381a615343218738918b14bc19448b38a5e15523b2c5cb0e3d1d8e25590448ec300ac827475fa166272a340c0290d01025e0178096874b12941d2475da0b6381a3adc2f721011d56184907e8ea700b4847474f84e242523a6c8b311891d161359072894f0a142534735850a3eda38fc45320bd157e0bf855e8e2b0a1c38f470b806a40b237ec29120c50a06135828083df09c40f742d985120b62353c19f201111a6228846885670a1c15942b9850e0ae2116c26f045907c613881f085ab0a2416a422984de08a2131c26d04c507ce13881f2853709ac7f4427d84d609f213dc26b04f509e6135827885330a1414d4037806e0a6214bc285052d0a7e142829e86cb0a2c1b242b5850e0ad215bc287056d0aee14382ba86c30a2c1b0436985160da21b1c28b06c50ff622983fc8803114c200431388ae0c4a32fc6a70cbd1a9635386a48c871a9c32141778e2a05da32bc7150cad1b3638a86cc8d331c5437e46418e2a1902007c699001d19be34c866e8c6f1a6431b46858d321a12315c70b0c551c1e38587068de31c2c37846d98e161b6231dc70b0c751b9638586e48e671cd439946cb8e6a1b2a33cc7350cf11cfe3aa87528def1d5437b46958eaa1a52331c75d0cc518b63ae862c8deb1d7437a46938eba1a4a343c75d0d0d) (ReplayFast.packedGroup 6 0xe425781ad0cda18d41398275099607440218c3900d209cc13a909703ae2f6a61cc27304ea425c0eb814917b530ce537824d15ad3016128827304ea425c0eb8c39192a2f0c0158c050351306624981ea8c6318c433381a8980b19b431a8bc182920b325dbc25104e609d426581d10086425c0eb8bc1180a30640a48145176d30662558039035a19b4358863500d230cc5db4c059786316c60c84ad005605040d6866d0c6a317c0314bc184a209cc13a84cb03a2425c0eb8bc11809317e0628bee980b12b45e1802b035a19b431a8c5b00862fbc0628beb8292018a5e0c27304ea132c0e8801b00222f04255875297830e0c090425184e609d484b81d503ae30e46438bc1095e00e40d6866d0c6a09425ebc66d03592f16046862084a3322462c8beb008e09420e4cc4f0392128c2578ca88393313c0e48152945f12ec80a47638c4a13723a9c039238d15ee392866f0355144e10081ff145d0b36023806884a3031403341c9996a30e41288c95195232bc25d81c9178600ac68781ac839330e464a84bb0392074c62d8c870a8a16b40d5911109b9094665a8c390af630141288cc918be30e49058cc884a33014289803904a22f5c0e481d3191a06b42d686670c4a424a128c039097615941428047240647b43118661053a0a6415b83a307220c341668d0519f6337c20182508a27144c602457b996a1d4c63e8039236a15ec67b4753850a30e43b18c77199200e48da8cbf0ac60e440d686650cda19ac358872f0ea6129c2c28bc50a2b1454330476398e646d42898cfb007215ee1c891c68a2700e425d8285035a1d8c33686670d62189414e82992126137c2bd85130cc1343e333862509be151462d4c7f808e05040344c73987231cc63b8c7f0072415c25d86670c4a137c2a28c56996b32d46548c058072343c0d6866d0d620a641848c04996b32d45e2920d195e316c2a2920fa3f206aa906cc390072482c5eb8cc90392074c64690570cce18942da9092a41700e45e281ad0cda199c358862509be151414c920986122fa2903c2e3061a1c525e2cc3904e609d425a84bb03a2014c5e25205807206c433686b1053132d661c8cb498bf00e461c81ad0cda199c31a86b10c4a0a74902854518bd4816139827509be139425a81d100860fa403451ed805647b2901c02b0cca415a900c27523ff143c8fec08903d533362a284de996b32d4666803923f947b68f686b2a3fb12ec02381ad0cca19b433386230c6a189415c806907c613828e8cc4d06c9313e0a991d104ea09cc24281d1090e006462751fba3460e928fcd11109bd47de25d84e10e4a47d633791daa3e716ac2c191a320ad47c62d58b1aa3df0fac5b049299252479e8f38a8ea3db19bc82b51eb802a0aaa8f4c48d05c5479e124824d15c547960e8801120211a1e8b786870d3609f28e8c15323a240428a8c49f22a1478e15c847f06c9478615c91df86ca477631486baa227128c8899056a3b700ac82b51d987c22e82812c0c52049475e22b80a702ed47563f4824b0fd9474e0a18068a3a309cc13a8011002607442468c4ea383128c07791bb835a19b43248143022d40de18680bd206d45462b291c498a3050c2d58918989f09d40f54c4d8dca19b2624d151164a0ccc4374c3d842a087a61cc27304ea304626a805f03a10946139827505be0b84246801903a1054e8e08c3d02a630441288c4d17cb12c4153425189462f94335872f187231246288251073246ea5f2cbe52186313a8ccc039095e46628e7c6650cda19a435a863b0e520b5404983390a3530e60a98c11187231348e68c3d238300e425791c0a39b12c486251c980fe19b431d8094988b0c5c2904c39987231140a98c11239230f48e5c03f075e0a928e4c4a300720e1c8e3d121036130e62518153182230e48628c3d007247060d8866d0d620a741ce8c50988712ec1594c3982a630441d584a30912428c2018c43186a30f401c81b10cda1ac401c84a305320bbc6274c35807e0a920a9d1c902a52eee02a82c682a7470401a91910cca19b433580e70c921cbc08c8117177631440a9819504a216142c1860b049e09f461c869f042e1a2461a916f04152eee01a91c1232219b43248117093612bc61e91a1177517660a2811682a7054c62684a30bb200d40d8866b0e5e471a8e4c3a118a1471e6288251238b16ac1d08582a37716ac2c14c33874e0a722eccc11043a054c62686010be2176461991bb0aae277a8ddc545189d17660ee815382a612a4627415398a209440a98035036219ac397866d0c9217641d091ba84a315941288c34a377054c8e08273237629c28e0c0f101de31148da8c34a377160c01a81172382093461c45d982a600d40d8866b0e5e19b432485d9237630d407785650742470601a82730b06045c2d3825f03b22eee0a18bbaa377054c01a81b10cd61cbc33286dd04a246d4622839520fa03c42c191b787c60d922ecc153021a30e410f91b5188a41f40a08bbb0bb22f928dac273175f04242ba82148bb3313c1848c3d04d312c48d0425184e615842b18215021231120a9cbe51822313c8da8c51095a086c61a821d18722ebc1348031218646dc8e086650cda19ac33485d90bae039c31d872f0d221ca428d8c33237615042d7803b0aca160c1c18251044a048438d80e90d2a08348818152a37730cc0ed91baa387))) (q (q (ReplayFast.packedGroup 6 0x331c85b922718962f3c02284e10e3a1c8c310863506be47640344d0388ba116c22f8b9316f60b2c5b24cdd870632b400080050066009c6538bcf19da489c67a8cc70ac60ef48f04cb599b2473c67a8d0905ee34342aa85ef0bf616f41c485ab16b532b622e845f097a12ec604cc4b216e331a5eac3f7196924b602684c3056d15568f78555243632b22aad1ef1812155466e82f71a25155622d845f125a0b7c689848706164684681855517a948a62ab83529853121c8d046278c52189a2aac555075e050c61451ef9ffa155422c845d23dd3ff62f7845908ba17ec2de8ffca3df0f8c8f7522788ba117c86e521d85e20a7a676c3ad239d250622d845f01120b82498c45908be24c22aac45908be1554676921d06a524b622d845f05c20b7c0098487055515562ff85ef08b20cb42aa892d244e24941988940a44f0cbc19a8926925b116422f892d123a0cec49752258e5e15fa498c92d07be24c287fc45d08b643fa911c307053d070e12082430422070c24c52218842107c4955115814e445239bc73708d1487e37586aaa43b17fc2f78556a43730241848d12a4331ccc14047378e6e153a399c7330d41485e87d85dca427009c062920ba09601b2848c5a708b211741f59090a40703fc1c051f38e5e1c828e7c45d08b603fc1bd50ff8526419a5fbc22104152f9e5fb90b717cd437602a82c29b23182c2e590fe8ad315a42e6820c9a77017c86e4c778c321712639c49f23892f5e0128d9117ae12b48bb83831a76158c639870a8dcb19243728c76836f01340db4d3b9b222f5c256856322ee0e0c01e803f004a00440d886650cd61b7439783650b060eec1de85ab1a7646b46a14d9197ae45dc1c18563095a009401f803d01e206c4335872f0b0636442d78d369b2300fc01e80f101ee085c69a4c3980fe0bd461c4bd7807a368c5eb866521852f5e36e803d004a00fc6a380f122ee0e0c6d18bd71b22004c8f681451afa40dc1c183f5196a085c6b84bd7807a368c01e802509522f5c86182f70cca19a48e786b50e52369c6ca4bd7895218ec5eb51cf80fe14148e751d189920b12814d029218545de07a82a2a2d316ac1f650478afe410628b84daa06f143c1724e67a22206b26d6c66f218503d601e803f004a004c00882a1096236241c580f48a370c0c2a1851a9b4f141417b91bb084a40dc28d451f83da07aa212c07f05ee024a07ac42522ed01f614580f500fa1882212c4250712351a212c487093612146d384250a3e0e2473882e3035a0c34332866d0c461b6490b8e69062e410473d451f9d1a39bc2b191db05ca0b8c332866d07ea0c3431186dd0c6a485c73382c7062e0eec73c8369018e002c0334425884a0e24746442585ee141403f81ad0cca19b433486b50c761ca48dd82d7207e024c28d851f061a0fd421280bd0a7e0d5c2258e749b4f0e246dc4d89890e126c242802500260044145835d22d2362482391f31b6e36e42b190570cca188c36e92031b5e141433084bb1b5a0b1c1dd91d11b4e122400a902b0429480e17282e307ea0c341b0921707760b1c6d651f38936480c8f98e8ca3a3158c07b91d123b5480e243849b241606b4332862323e639ec9098e7105c60c5c18692171cd147ce2b191f2a37701fc2829202a08f126c6a28d471a32158c86186650cd61b7439785850b06176c2d68d411a6e085c69a8d8ba08e32d26c4c4870936121400980111b1646ec2b180f11b1231341b383f505ca34941fb844b1a55362662692190ac603c41b283bb058e0ef46c452198ac6430c335872f238946ee24d91baa42f12ec90ac047056d46ee2b191bb0e8247128ddc0f10c921a02117c22f039d362e24d80251b1646ec69851c1897613828ddc0f1237546de1a682c49b17362c6d191c1236e3d1a8e0c0252381362e009921501e2121c58882f7060636446ca82e505c644841fa830d1b16483625d83bd241a0aca90ac0f1093600940d6866d0c9218d40a18b1100da0244089521385ee2c42908c715241b47741b1520b86062c42901c2f705a9471e28b8b30a36f27a410b81e2a2d3121c24d8485004a004c00891691d123a2c6da91b707760b1c1de8e64a36f158c86186650cd61b7439783650b0603dc2d78e41042e39428b4d169058e0eec90191b71b3e471c7f352039c3634b48e3c143238d46de0789203028646da901c0f123db41ec86151c781e2158c1b286e70c96045a8b4d1691f66361c0a1907ca36f36842b18365189b31343855169877a0d745888b2d121e050c6cf8da11a5a0bdc8b4866d0e1545a61de83cf07a217e40c3916905c6243c73681431b1945de1c583891d1545a637286bd061a0cac15a82b305ca002c23f83f506d144a62d19168a243121c2428317058a00641715093806200ac6905043a0120a7a339c6730ccd343e20190a29a0b00e48bb4cfb87061d4a67bc4ad0aca06b410580e70cc9337e316869a999306548944cb581ee32d265fc4af007206c265ac56b06cd32368eb87189913088c1294753895e1d4a643c6110501129e18284a698fb11fc1054c77a36e045a2ecc38b0bb131ce332866d0cd61b74324872f06ca045c1f1858298bf00e48909056989f00e482b866d0d620e7c14e4c3987ee0b5a602d0430a352f6e2a584de976f12ec26f425183fe146a0e4c1ff0402232a0a9c153189e07241288bb7180a) (ReplayFast.packedGroup 6 0x59e0b3816b02d143ce88185cd22f1439e344822aa17f03bc34050bd92162b241278b1aa1772b545418249122d42de7ff8f6f0a8a3db284fc03d00e5424e02f81cca123245c833cb4f07d62d22343c61103361a1a4d4cc47135141961b583b0a09715147ca50298a760d4a80ac1a506a540062f685f90b89272e2c6812913953ff6119818c9f7f0c7402f82c49973004c65c4d1387c64152681c6a919ff188c15c4ced830e0372673c5ed0bf216f266ec3190a41334631d8424998700b46614ccd80aa4742661c06720ca1cd265ec1f70a7932e600c8072996b05e40c180dc995b3e9c7e282f11c39328e02a82c4841b1594077820c812b003404a4b8380562e0a200c60b080132760189028992f00c48f64c938a6a463a62fc4a118bd0f0601983c08a37127428d4c8b893a333263fc19722f913f619f84fc98f3067c8734c61873a2f9a62ac0350359313e019921c989709c48eb4c4787d64582620c0a7223130fe0aa90f29877067c8834c31895e30c25cbc135172d30e601c9092986f06548854755832e4412142c2850ea90a6e30b829a918b02bc4624c3180720a6260fc1790306038a5fbc4a10e692f9e255829c97c7100c1724bdf8b4645025edc4c5098e180a115c58d04551c46234871106292f2e02e82c2978f006c0999196977b076403b4bb1899a0b125d2c05903192e5e0e0824297271fbc1f3886897172d3459a83e712352e2612c825d03952e0e82580628f1b1e3424c4b6b832a067c0cd87e296bf169c8b64943a002250c80083dd172d2d162998498810f021c20582e4927f116c89c4401884e172c8a5915b0eae05ac200493d832a4432367c24b0492250a1bdc3bd23550aa60298072845f08bc1cf83a1197108be11782a90706122484f912b0d9d0aa61c182a9070608bc22e845b0d9e47ac1bd46cf8d9e2f2c1ca8bde8d9f04347f584a30286412c16646bd8d7a19b21afc02918fd08be1af8b6b0056128c0d68cb5094608bc33386252029191e3238b868bf7128c627435fa44e17ec65e84d906bd17ee9138c610a9608bc251920e8bdf06b433686490bb303c42ec43c3872a160a187c0ef041508be25d84bd078632d41178b5f061d08be11784bb097a32d42d585fb09b217bc2de83c3127a1b3c49a83af127d24f611784bb097a32d42d585fb09b217bc2de83c3127a24fc1d48934927f116c49f845912864884656493d845e12ec25e8cb50b560f0c23b847f0b061d043248b8301e22e1a117c93d097612f425a8b4502862e245b592271882074c029822e968b12f425d84d916892d7e2d5847708fe2d7a5c4c4bb097a32d42d583c308ee11fc2c1873b01ce24f425a814316d6489c6208c79126203bc5fb4b87806a045a1e1c4bb097a32d425d84bd09b20e241cc83a1170632b41e186ce927b12f425d84d9127a2d161678b4496bf00e485f493d897a12ec5af85b50bf613642f785c508ba116c22f81450f2a24f407880ef1706419c63c90b7186d24f625d84bd16be05142fd84d90bde17142da84591286117449e83d908ee11fc5a28cb5005e42ec8e24b8388ba117c62390b719852dae22e845f178e42dc5de4b5f88ba117c64590b718752d1622e845f17cd24c60e990a08c5f19c4317474b808a461a3a3c4a317b51b3e1678be28cc30e245c346598b5615fa20fc41f1749144628884da8b8f19643a344678ac6160a232c0450ec10b3e4a082ce87f700c482b43f98d6a46ea1e1c3ab239d0f06178829886bf17fc2f7845908be48a2167c2cf0627116422d8448859f0b3c6128c1f05ea30c42aa85ef08b217ec2de85ab078226842118b6e859f0d7c18982cf05ea3ff21e0c45b16d50b3e1af82cf06260bd467685550b56116422d8cff07ee2da422e845b07be2d7a189c55519ce0f042d58312878317bc2fd85bc8627116422e8b4b1f7e2cf2188c6cf06250c3e22e845f097a12ec61f90b7192d0b3e1af85550bde17ec2de82cf193a32e42d5830f187e0c4422c845d08b62e4c5d083e1127d0c4625e85ab0732127c14483f71946312c498856106210c3e65c85ab1762117422f90b7061e325a188c6610e950c3e22c845d089e116c22f8b2916962d1459e8311061e119c23283fb07f20f0c1e089ca859f17ec2f785bd06be155416785ab1716171a167c555059e12f425d8cb4859f155401984a1072e488c35486b519ce30e435986370c460a142fd85ef0b7a171c2da8c931706312c2478b890cc20b3c62a909119a20b345ef4cd18076074c5c7c05300e90b3e22c845b20aa24b41ef82cf16812e2622e845f058233425c1c45908ba116c1d88cff07ee2e241ef8b82971700cc250845908b611fc25e84bb196a33741d183b124462e2c5c786af0842489266ec033239e0e0c85e9222996b117422f8c55216e33422e3c30700661284142845b0b8e339c1cb92230d521ad461c866116d624c622c845d08be0b3c5bf8b7b07c224c2625c45d08b6480a61cc45d08b612042b08c39240633fa2e3c0330942116422d83a324461abc39785c707622e2c5c784210b0d171e1d184a108ba116c07f83810ac2160a1afc55508ba116c66c8d0d00fe127c65a838319ba0d7c65385c719ea0a4c8338c7b0aca16ac85f45c799b201fc65a85551a1a33742e3835f8aaa343424f85ef0bf633b467a85bd0b5632b4144845908ba116c22f8d03077a)) (q (ReplayFast.packedGroup 6 0x241c0fd88d694672b045194a5f83fa20a244ac89516022c240fd8a5e96033fbc84d4895960222520e4c7ef0392245a580cfef10c12ba64d48c4707d22cba560c20103fe28aa53ac0ff0761290e52181fb10dd28ce52281fb15a924be94a8019254123562fc83cf246249822ffc8d50d0649e446a892f0a5e14ac29685ff146628d627785589467095c92e8a7e8bff036c94785fe925f235451a824724f201bc93481dd09de1544519807112321df4497489d9142092c44e48db91d2092c46d477d8f02092c3be4a3591aa28cc48c852f122a228c47b890b0c1e067490e843320b128ce53a8a33049a093c8e74a3394ea2354519848b16bd28ce93c88d514ea2b042ac852f146a0cb406d8a3316bd2b463028b06946717d4291852109664ac42ff92a5024610641f58b0112fa2a845738a3315be114c0a8819104da489251ac52f146a15641968b5f033617d429084b325660fac95892a50d4610643668b41162e290c6208b24958313bc5af4a75a4f229d446a47a78f5a09243d34a758f8201bc2978bb10bf22a1456b8a4713222d2c594826f0252066c2288617014e0f9c5998a350ab20cb458d8a7f0866458c2348ac11f6d28d6038855109de24be5e38a7e91ab2e9c93288d5048e419a46acad1174e49940d2852320ce095c2ff812319be28d448288ab11aa23c4497928d249e4aca51ad0ab146a2a8c4bf8b0b15d229d41388191029e181464650aba51a4acc34d869325222ac48818b5099bf4a4c9378bad158a2e045848a5f0322053c3a2826d08ae029c66f45ff8c0217fc95092b121554ae6221907ea0cf14248335265834a02bc1a680e295a32e9c0d286010bfe17b428492a1256202a40c680e302460d34833824720fe2b4494988f7251a4acc0fe869b11b22324874889a95a349941f4929103224ae4568844315994ae695981fd0d3629248748a1ca4cb49bc0c892b9146e2c345528aeb2206053c93252b983fa4ad45138a63256f43a434d52b58c2a09f2958c08525414a3e09c8a7e974f2e9c8485275a2661a6a5d3d275174d32362e6858d08ae323293ad26b07d64a3a833d2730a7a133c0ee4ba7a526419c9498ba724ea45f220fc41f25614ace308827ca563451c5d5441fa28e2ddc8a3841ea55f03fc0904229825208a293dd27b15914ab61788e60a55707f452e52a98a2e1c3a941c0470ec146fe472824b12092a6654c91bea09b00ac82681a8a4f349e4070419d8346065c0ce88a0a4f34a0c2fc8ced24f20d3418e92a787aa29fa952c44d08920ea420d52798a1249e2951c3e907c62cb21edc90f12220f6c48c52a18a1207aa4d7c9af12f94a7e5ef8a7ea53b12c491e529b802607aa94cd07f06a54a5e26682c099db05ec6765293a526251a938c48524e14a560ef81e304ae49a2937d26f13014a4e48381fd11ad4a4693e8978a51f23dc0fe88cca51b06540cd88ab03fa226a945c1fd144d4a2648a824f16954a1e1278b28a2db45cc53fd16722d904ae095812914fd45ce918917281cb05ec0725285920606444be528381c2154429581df03c6095c9349281803207aa93cc53d24e649e2935cad324d62d2293fc6110c2a2d3a93ec98f03fa257a568cad115a949ee58c81fd147549e626781dea4ef291c0fe8b4ea4eb07f4523526f92ca07f44d949afa4de26ba939c6010bea17fc2f68bdb247a49c6243853ca4df07f44b04ac182a2053c560526d887a10ac5b452698c0217d42ff85ed24d12b4656c8ad112f12e9e5d38b0503fa296a935c1fd1485016602c82c4a4d342740e85267a45e0ed2932cc4b0d2d311e6238b4a978f14b429780e1194617e44e38bc707aa460c0bd80e296bf0fac5af524d82f64932802d0052329498e296852f0bf20fa41f1877310d249544354a41a4aa29025afc52d0a5e17e41f48b5f24661eec597926186da271a568cacb15924364568525f80a204ea814c45723351e8e29890288f031e0412687a28ed71dac1268766a4bb17e45cb903902722ec491783d69f7f13347df525b898a13da92cc3750aed490e22b8c3f0b9e490a92bc129029e337a92ad235138d494e0bd83d2a4a3095c916524f8d46439e0a78c4a826b090411f81350399196e873865a81cb061c072524d830e038a925c209247149261b683d2a48f007c4e35245a33617343a885dca4871bdc38d5241887648fe8c0814f229148f626284f4968b14dc5a2523b84ba461291cc5f50bf20db42bb5237842208fa91ac36d24670f4c1e78137058948c6149828f079d48be1498575093148b61088240a4570db41e752298b9a15f42ee5225814e0b2c18851e187aa47841e75223987e447e88f8c408eb3172c0a885dd02c71d640b152218b16323290ec90b065e2432131c5cd04c5486e33e8666a41f04440b3520b86aa1562901c13904891c5e38b8468a3df06ec0ee51ed82f2105a8f5cb4f07d22cc254cc24f04922a628f0c13306fd476612b81dc845704a411551d78c2e416682c829aa39f0fac53951c595ae2b4c1f588f6a32f12ec889518f87c22e128bec3eb15ad45e61a69062a2c300ac9054ffb9ff637946ec82ef1bb5456e6cf8d8d05ee34b28a5c02b23b6011c82651419cce2eda89cc139048544661ee9054a217006c03945198a3219a20dbc4c3036d441e0bd8474a20b06543a2501581ba405407050358dee1a720b4d03505ad) (ReplayFast.packedGroup 6 0x89c2968b010bfe2574113852d148205d600f85ff12ba089c9318810824b37740628d74803f2574388812502ea17fc115801f05590c562ff895d078a14ac0f580191972076c7db9268855b17fc4ae82270a5a17fc580401f8322093c0fd83e90e8a1a6c156801f25410ab63498227220614b429584990a5e17e450f923507c62882115c2270a5a14ac2f685f9055a1ebc24c83c5154e08ac18a8247049a337c3fc43158a5e2bb422b87af0a5a14ac24c85f90186044457b923507c62bfa156c1910a5e14b429585f904d6093c0fd87a114aa126422b80a125661a8c514814f02ee08ae091812924a21fe2113c3c5146905d6092819112ba14bc296852b0bfe148c2fc8175065a28d411386050456209c42b876f04e2029c22b84991086053c2e689cb106e095c18a422b8bfe25740928175065a28d411381910e2214b429585ed0bf2093c3a2869b055a115c2c884990456095c66f422b8322093c3a2869b0d260fa430285ff0a4608ac33188348457064412787450d3e1a2434d83e921d208ac1f18849041248e442542ad8322093c3a2869b0a5e1302113c5ff10e905d6092819112ba14b429585ff0a4617e411386050b1e115c1e28a3502ea0ab41238ba7049e209c3b78843093209c40a785cd062b48b4091813902ee216c2c58718855b17fc4ae8191146a05d422b86050a7e148c1568827040e210c138867d029e173433389cb106e095c6ee803103510ab62ff895d032205d429187450d461a6c3668315055a0fa487485e08cc7466c8c088390b16082491c883a8bc321241f188d510951646874876c82eb115c30281910a4605d405388270ed2209412783e90e8a271c2e6882b0d36198c349858b2302492c416458f832214bc42b824f0e8a1a6c260c6932206211a113c1910a5e17e4431877b10662204135824f014e115c959869b10a60f140a78a350c5a271c091812924a22102092c7110bfe1fec0928227048e25742ff852f227e1e7c2f685f9078a28d44e384c1154a337c0a78a3704e217fc297880d08ae06442c78a768983091c2f685f903f6092466f8a16844f25742ff852f101a049426082270ff5130619990aa844f2574297913f0bfe203422b879f03220f1451a89c7044e13042f0860b154a29dc0a7858f825205dc34b9102844f095c1138ddc8983064429184c104e207ec5528a77029e1734094817701861a5c38c81112302163c57a820924722bf2260c191146e289c50b826b24ae09f21e2c52b0aa224bc65c81ea844f024485541258bfe25743cf87110a5617e409282470f5a2e5c94d8073125e13bc2a88fb7138d04962ff895d0a5e203441880a70ff62184305826b08ae1e7c0c8827d0d4604941968a35138e06442fc8c4702ee04a46468257107d04962ff87fb10c20644305827d0d461b344ae852f101a20c4053826b08ae148c18a869b0d261a8c2ff81910a4621440a7919b230205dc2b384c1078a089c09285910d0a082a406c87f14a607ec57547fba11622620dcc04d03711c46388880d11a61c4440687fb12ba14bc912889115a2148c2fc8199105e2a844be8ae704da053c2e6845713962b0412b91330c9e48740b28ade905f0664912826b049e07ec4b08a2314a2053c2e684570e8a1a8c34d81770252285412b9132901b257444887110a5e183c0ce880d121220bc0fd88fb114223a419b9108905f226c46488d1086a43ac19b8468901b0fac44847fb960e07ec52e47f994f207ec50c47119122257429785ff0a4617e4388885d0ff620bc449880d109a21f45b5824f107a053c2e68457014e1d1412b92748e2322444ae852f0bfe148c2fc819d07d61f8c3f388010fe610d405383df07ca1fdc3fa87f1065e1fe438882ad22c522464ae852f0bfe22447f78965211628e45aa8754947328e40fd90eb144d28e68758aa4945b10ec86949638a2e46524aecafb0bfe22540e48a2d14c2258c4ae8aa3029e43a43278bc715c1258e0fd896320ce02445264a2d8332080430681ff12ba28e45168a5ea00b40148814a2d812228b2484c8d903f624223fcc8010fce1fcc3f887f90fd6109c911483d95a2217443e8893107a21340cd84570b1a466c34d92b295a3184456852258142027c5284ac194e607ec50a48919582224290ecadf087a2c1a8eac43d1591295e2a585471fcd144e2898a5715e520160cd81911009298651c81fb14c1295e0fd8a56910f221c42c51cf9eda16ac7b84887910e07f4415479f8f3e1de25aac33d066e2d52855cae303f6293a4b2c98103f62592845ca6303f62c327f7c5ff10e52d7e084837e960314bc2fc908b07d22d7c5804a4183f63fbc52088cca1373124432495d92fe07fc4ae4a5f83fe297c516917b1435419e0cc820103f6093c5308963149a289421e893d224a4aca51ccb0b03fe28e282cc1fb1199290684583e914813fbe0fd8a469f6f17b42fc8cdfa20e48b2646c123025248b441f4c47829e21425e3c43d02c9297e0ff8a5e8f5b1eb48ea8ba7849e093441b47ad90c21ffc124883e8e231824388479f8f5a07ec3cf4b5f8f3607ec3d54b0983f623da580cacd24aa2b3a520c52f0bf21e6c5208a3e95f717fc52c4a5f945a145c51c4a5990aa297c4384a3194622c044164a31946207fc0fd8afa946328c41008a589603216c0fe888a91a7240c0fd88d29583296c0fd8b04920f)))) (q (q (ReplayFast.packedGroup 6 0xacc27b84c9199d0c3e01b8cb7007a0c3c8098d14861f1aac36886230db21c8c0738b01185e1b4c6678d170a86127426f847f097a314c0e990070e6208841878c848da7115c22a8c428d57115c2288345017a2d7c5de8d14896b1bbc1f74037960230bc22b845508a20e7c01b86b30d5e1aac33786ef0da60fbc1a28145028602f46488bdd177a34541fd8c0e8567115c22a82b3056a415425a804718a613dc0eb8bdc971b01fc169444182be11021b1c45308aa03c41b147018d6a1c025afc45708a20d0c2a58c6e966718742374b01960232dc68b8b33007e115c228832d202212c468a854316ab2c645878a39162d2cf602382b496672ccc58091cb196d2cce68582ff1a2d2c06257920505f6345a1a4c3490daa19a2535c45708a229aa2b5c0cd18dd082e2b5820a85af141416b4aff804e019a57ed1f50d7d196e30984688347068c8eb40ed81da03ac077865a866f426c6248b17066e2c3a57dc2730b32180a57bc089206d2bb61a780ad00f22b4602f8ad095d313b4273849895cf3fc40e84ad189aa0b1234cc59f07a9173e246848709f105562e78155187e1a641334ac1829e440c89a8164955b12b48d34aa7829e45248814a9d9ffa01e2058c0190162073c03c4a979dee3b6c17b8dca94ef15c42b6860294db166c301857107ad080e1fd86690cfe080a535cc310d5a0d0a530d1d10992016402f807894bf132c0e746ad8daa1ab252cc1d52151295630c904894a718741a8904894a316542c98498949b09740f140d5833e035231cc5970b79109621286392375035686580d48edf08043b74a41869628e6297861d0ab9277e1e4805d058d01b62cb83d480d701b4000806a938712c41554887890a122491991e106fe006c16248139026270c40f81fb13bd144e2898886946713443014a15942a13ea4dcca3314b1204e4dc820103fa204a4dcc9b903fe205251acd3b03f214ec94b4a298c3611ca513c023216a014c0fc4a21833e09fa069d0cb01a5287e2fc8242942b076c26584f49397142c16f46cd8bea17a42ab46778bd217cc2de416b8c2a149c0b581ef02da05c48ab416b8cee19d434a869b04ce05ac866467b8d9a19ea08dc61b08e9018e062863100c5045608d8005022926fe26484f6935314148dc47378c26065c39b497381e203bc78944a18c26182458543a7874e1d4a1e0c4a1078113f60ff84fc899f1424267496b8c1e2b42402c199100925962cd924892bb167491649438a5243ba49dc02d18c124e62d1913891a7135484943ff88a60ffa188c45706211b9607886e4824f04a409348c39186234c4a1431d863a2ec2497c30305d2376a484c1fd1379241e75f8eb1061236fa479d0f5218522de6fd88b705f60c0c1748de891cb239447982fb06063762479cddd06123d32472cf6f1ea60bf46f248e385d23d2a46ec5af0b6a3bf246ac015003601d2469c9391185234626284b109ed230e5978b3307be2cb2424c849073a0e7c71948b7916e0bac17e8f8a916f37cc1738e02916327c44f7833b13c922b694f825e913b01545d8475f8ebe42cc1cf83871d0122064408b8c9137060420b48998aa2038206fc1a5069a037a448c0ad01b92206440893307b224ea440c3e7231d21fe4eb89f3049e22e243ec8c3116e07f4458454d8a9a1dba431c3dd1409133e2678cbc866b0cd458c454d8e721532430c38b07363f6a42ec3a107320e2473e485ba1ea32fa42bc9bf13b607f44ff485389463f9a428c4cf03990e4e42883a707263de2428cf55072a3d3a425c5650b09212676683a11c45211e0a18e2c907f1cbc41ec5630b0920ee0228b82906f26ec4eb81fd13e120ce59c83dd12291b3e3678b1690630cbc593482f93e627bc1f588b8905b12a43b0482b90563e9c1c48f9a90570e1c1ce8fde8aeb15d45af4827806a34e2412c4a90359204681c8a7e901b2c4448583e91635177e2a18b18833b177c0ce47ff849e24923fdcad515921fe619d8ad28fef228c3f9c24912d51cce30a8733219d1f9e0a78cc88f5f37941758f668f4f05440a78aac8bc31e9c2f0419d833a4a123d3c24f11391e86125824f11c91e7e8308b4e87b70f6c9518b3307ba2cf23c0c5f9099a48cc94b46cf9fe62d22260c6cf0982093c47147558336065445143158eaa0c523beca6b049223c23bdc9a915d224523b7c61505011db61788769895e481219ac335161d1d6e125824f11c11d563be824f0f01153630a854c8e3303f40904711897a444a342c739219919f695785768cc7178c13341c384ae070a328c21b008117fe1f588a28bbf06740cd81951151058e2e6814f02c6177a2f0c973049222b22c8c19b032a22b22c7d0eb0ea914b60a5844889831b3c54b43c591e6092453643158f4e1e52156c249153908ae6be80c51bcd0686283831905bd05d60d08174844f37fc7c3875b06160c1c7c54175812210cc328401f82ea007c11388a103f6226a113c95d0e22007c0ba89070456095c2ff895d044e0c5492392a084572424302852f0a46416447d88cb11ba23a422b82710b1a43ca0bac5ff003e1f8c40087ed16d61ffc4ae81750a5e1fcc22b86050fce09c43b3852d0a56148c2fc822704ae1264916925d0fd6048c3fb814f0b9a48820bac5ff0fda257429787f308ae1ffc30285230fd21eb42c692b30d36466c3f5401f803e05d44b285ff12ba) (q (ReplayFast.packedGroup 6 0x115c22a8b2101ca2cdc196846f0886115459680e5065a11d40be8b3708de110c831802d006e115435c82a3063e408480e852f146205bc0b9cb97174e326a0b7c17302de115456e8999124230dc8928a2c8d73115459f44db81ca2cdc016803708ae115419686b90da215f426d847502fa2df41e6901c89b700dc368857d0d72039459b802d08ae115430e8b7d16ce136c19383cd879a0c7a368c0e5166e115419686d1088611bc238861d034a2c4c22a87f9067e2cea3fcc455111e222c4058517087a341a368c45516591ae62d380e5166e00dc22a832d0bda11bc831844317721ae42978b8509b7169c2be84db067e2e722b5c3a1184d0f361c182ab007e0e64368840307420e24610434382ae008a190c3990da10c7e1ce8399071232942018ca081cb115c2288b25166e00b401b844f08a20cb407282930ad60dac1ba8b2f168a0a741e382bd16f2126416d901d031602bc301886f063e2d2419f8b16863f114430c8b4d0afa2d2a14ecb4506460ca416d81870d321262072c45508a22ce459b832d186203942fc85f5063e462c1e940e5865a30c415e828f166e00b45bc8b37065a0c840c3901d05ba04cc61882bf051e0a5c0168037079a33e41a186ad0c521abc0728297006e32ac255829d004a008a1e6c32d18620c841e6844f0312180c59b8187203a0b7409982bf057a0a3c815802d006e1144011891515022c5c0728c4709ea2d242dd87f9169a09245a04c478c322d2c5a6857d165e047c1da40e588a22c5c48a82a7234203944c6886f01222f840a18bb486430cb461882bd051e2cdc01683d30be6166c190901d18870b6c24c432183060c8420d4c3187a20f3c0c385f9065130be08d859724a5305687e827c97a7449413e4b418a2e323a59bcb4117a60a5c016845708a611541968c150bda186c30e8b3716462d0c5a38b150652145c15e84f51a2130565a08bd3065a114c8318c1508ae114c591852f15ee407260acb43182a2c525e9c32d02fa11d430e845708a62f4c5918b15015e305619f886c97a7114c5a14b4188a611445a04bc7873a32aa1a1c38306852ef60c1841a8d73115c22a86b8970b220c19f8b8497732d945b3857d16ad2e9e1748cb0972f0bf41738bf8971b2ca42be8b2a96f317442e984988e7b14bc80e4701815e0ca236ac03f05551ae65bc8b7b0afa2df231cc4ab0d7115ae22a84511671136e447857d111910fe263859b09310d0e67c82a3072232aa14bc0370ad60a5c2a1845708aa114421f870109b618e417f85ab07320d0c36a83ec8e0311542288ca10b560e2438083ec89b710fc016803709b61bae1d08389218a308226dc0370b5615ac2a1849f0db61bbc37587210e7a136c5afc47f0b0518e667983890c7110fe2b5854316be1364196843e96bf15ac01b829706062fc42b5830305fe00b46008b5587520a8a14bc49f052d2c061cc8ca48e6b0a9c1d947238c3611ba36ac6d50dd918e631c8cf28e030acc35646f387422ee2368c3a1184515ae368802d0ad646845ec456b806e1154228856b1a0e0e642d583ed23ea1bca2b5c6d1005a00dc22a8451218a30ac2d583a107da1ba436e856b05451b4601b849f0e6a1b4460546398d5a1b7c37586da86930b443808362868b186c31c402d806e00b41a483448e0f006c09046db88aa11448b4443f88ae11445aa434989360d246058543087e0a9401e8bb50e46476a21fcc0b08a611541c1843f0dba1ab45ff83a918020bfc589836b162910fe1c1845508a21ba48b44349869210fc635456b87060ea43568cfc887f115c228854306061b6c1a14345805a12c401b8c0709620d146808d110606176c2298451218619b43838399087d0d162588d11218612c4688830308ae114c228866d0db20d140638bd3007a2c5c58a8443054900b6016856b19620c0c5f8473597e231741a4c45708a2152c1fd80c906911c8e33386250b5613922b5c02d17e200b4658845708a215ac1a286db9b5a1b6a2b5c02d0ad51b5e35e86d2852f0bec14b46d185fa0a5e22a8451073a16ac14b921f07d91aae22b8453171900b6355885b09361b5c016873520e21b4236bcbd9007241c2355c0370dae0bec244849b08ae1154355804300aa0e7414b86a90d5e188c35a86dd0e0a0ad416886ad06c6330465d8cc50e621c8a535c3ab21451aae35591450e451cc61d58d0e86c7114c22883628e471b5c17d8a6b0a8e30c4359866f0e16305236bc6d118621acc337903118151ae61c886b88d570e7435546d185fa302a355c0bd09361aac17e82fb18151ae614e90090d5b114c22a856306c11aae22b8451068a1ab414b456b819231721b1c5db087d0c3e22a845102860e2c1f7836305671b743744037806e345c1818c0e806f00dc1878d14806f00dc65b82b304d22f721f9c6ef0d750c3e5808c2f08ae114468b8543093a0d0c36d866f18a90ace22b845107e60acc6488b01185e050436d863718de033403542b3861e0aca168c45708a6141416842b385662d7c68a430f856634541878bdd23ea1b6a159cb01185e0c3c5ee802908ae114415981d518de314c0668045068a019c31b86da85670c3c5ee845708a20acc35c86d507e715ac1a242b3806e32dc258830f17ba2c04617845708aa1144159853f06861b5c37783f314b213e462984c920aa333a1f9c45508a2169c0a183f28567) (ReplayFast.packedGroup 6 0x145625285630a2a20f2325c28b05ee0224797463786163d0c1858b410706129431b8b6509623d0438584bb0cd6199c39786250b562d7231bcb410706011c0a1864a85172d041c1830305ee0c2c38a848d173a0a2c1d48f2b1e663d0c0a186371e42011c325c4a5174d18de5dc901e85172e745e18b7a80cb050c078828b005e011c1de8b6708fe0ae435f864b0c6e003c089808b00c92f0e5ce814301e22d041c18c9696cf050c078802f008e0ef41b28b670dcd2ee60088bb3862e0b125bec0f116f92e765a0830b0e2a121c5b283a9234235a45eb901096cb46846b5471596820c2c38a8b9d23422d946b583a91ad12d965ce8b4116ca0ea45bdcf3f094a050c9098eaa96cb0c2c17b8303173a2dec5a083831e563ce41718b65062e12947908143008e2e9e3858b830cda02443248114973b2d040788715070640445eb8b7d8286325a38acb4107060a3418182f7061612c41508b7d0046010c38a8f2f1e6e3d145b282e505c6448479f83f5061a3c9407883bd24211c561468b4105422df4011804309620c0c17b830b173a2dec38586650c461c541d48f2b1e82481c5cf471589623ca479d82e322420c3438a8f1e973f3cac8908f20973b0a345a082a116fa008c0218383171b03c4145802f0e1632745e2866496fb2d04258849b090a0e0c01782f706162df45c68f291e5a2e6e7978b978ac616ac5564b8d803603a408682e505c60fd40ab830d02660b1c5c68f3f1e8a48347924b8d8e16199433586670dba1cbc31285391e763c7c5c2c5ab09762d725bec3a906e60b947954b659e5e2f8c7a14b41968200541524b41970a2d045b24b678c9618dc089809100c92d965b28061021a413c15182a51b123cec0a18b6696832d045c28b7d16ca0bdc5ad8143209e2d9c7964b4186163d0c385866b0e5e2d048278f40970b2df417b830b07420e2c79f8f4316b63cba5bec48905452dee7998f2717c63cc25b3c49d005e476c33691610c9218d404880690016044a5b2c2f7061603d25aed0410b0d2d6e201837e81eb0a8c89582a5090e35ac6b2801301ea2f8c6b44b5989623c6a5a0c0350b5631cc23f9112967306ec0fc473786761cda59bc24903fa1532411c8230402278a22ec45d22352c96247848909f12af62c7832d01c528c61a78520945b15bc10a494787722f8c1da416d8ac603c48de40d79532251a068c0d102da035a4fbc39b073238ca4cbc60b02a210ac6644941a19e053c8aa4175867a05d248fc60712c524262cc85c4911f0c0417f8df2841703dc105488d894606aa445c88b05fa0c247ea488b9f4a0c0c7c9480b89d613c424c47f993b224244fb411985f604623e2c387073a38423bac91f16ae0f8c5ad46d1890a0b1a35cc48d22e11a2e13a861d0a62180a32ec4f30c32096c2e242418b320902315c20f04791556258905e889f271c2ab42cf862e3332144cc5b17de0a240628bc3059e09d48ff8c99195e0bdc282815321860abc33285450ce21ad465481b7237632541868ccc859f09d48ff8c99195e2fbc17b850518b60a240ff82af89523014861428997de09d48ff8c99195e0a168618031045f3344336415d897a137a08cc2950eba0bf417c8e148097265c5ae843516b101261448bcf08b6117c1428ca70092336461482de80930a245e78285194e012425182690aa90126601807f05122f3c1428ca7244e331c1438031035a19b402586b90c56013408c80491a1904661c1822f233a1552025c269059d01263688031035a19ac397866d0c92199436e807f050e2ecc22c844f08be1ae431591b102321614556804d009601240c8815d0cba05dc34a868b07d645bc67b8c7b230243fc67a8365055e2af2142cc03006212bc0d6866d0d620a141ce8d0c850b0a1468442898512250466c42899a1a12b4601807f05121dd401881ad0eda199465386210d7230945f282ce8eeb117422f8045008e3022375c3bd23651ae607880ef0d711b462b285630d7331ec87f8cf48cb70cec32d45dd81e20e5429cc56306cd055e0ab810a879b128c8fb437591a602e4568434384ea14e43014327938e157218fc4c9058105660ac8342853b29f41258acc852f069423841738bba43ec959416f96f2126416d841881cb464401a80ef20f500de2648bba805b0cb401b802d166e03940b7829708ea05ec0be8173053a0f3480e83250bf214dc299828f07a60dd424c429d82e60394196829708ea05fc0be817b166e11bc221906302de00b42278327063e1f1414e43278eea0a7614e83270bf22d14330c37507a50c9e5bc8603203a166c621431f82e603941968297166e11bc221833f204e2cc20b9c0e5166e0cb414b846f0886115c58f80e5065a0a5c59b846f088600b422b82a3161e00dc0168b3701ca0cb414b846f02e6100c375831e852f0cb459b80e502de17ac19382970c3600dc22b8b8d163d0c9e221814b02f611c214bc16f01ca2cdc0168297054e0a8c221836b07650a5e0b780e5166e0a5c2219064852f0cb40168b3702de17ac918829d01ca187430d84f5052d0a7624782bd05390a5e01680e50c3a2cdc1968037052e05bc2f6861b064e344426dcb35238e2c42193c383079a0c8c15e82a309ea2f1a0b7c0e5166e00dc22b8455065a136c0b785ed0c3618745bd8b9f17362d9419f8517111a069419384710806110c3308cfc82df))) (q (q (ReplayFast.packedGroup 6 0x163a2e8c055063a01dc0568b8d200e174412c8ad1173601da2e8c31d00ee02b451a8055171a401c09c8075007a079c25985d0973b0054009815a971b44ec5d881f88a5b14b4226431d863a01da4dec9d703f626ea40cc9bd10310d461a78558864f13442d18bba863b01545c6831d051e2e6c1628485091e20bc41b83510c3a0c9a5cdd265105d2e5e9328a7e971b0c7402a85cf253601d25c3d0ed08911c3e21a81970e1d2e1630d85c496f700c401c8de896cf14340f5431d863a20da16ac30d05a92d9602a9164863b01545b2831d069e1864666855696cb20dc30c855b113b14bc44e49d9834a046a4dec9d903f626f25aec609086a40125acc2ef1ebd2d061cf875295fb04cc15d49cb9396152c82549cb9f26151c7d24895834a038a289c89503920fa42894973a2761482445c20113b5220e7a783891ea91c5673183991cb91bf61cf839d1d190b26268859705910a6617e803305311bae4458e191116382444582fb1be11b9620184488dc7100c1da46df80fe024a35bc0af01520b8a2e8c28f09aa174480346378a62007a075c13d01d62e1a2f7c38b0dc917464ae84988aff3bac1ce8ec48a7302b40fc44b5a2ee0a921b0c0af0a5e0d3c80e42bb8b2e0f4a0d0c197084611a20abc34b204d02fe30d91788107168c901406587160192013c0bf06123a9c0418e95004e0fec0138545097a12748fc4083804e127417b8309017e3c3c1818f111d4e15141fd823b1e1a010e25d91f8804f02fc18482f71e1e022418480bf1e2e009c71a82bb1d2a0bdc78783031e2208ec7868ea7096a0c2c78a8083051231d40ab805300b6010c06e846d03420d84205906d1e0212fe12090b08817142c20482e486c3173c27d834f05c5055e18480bf1e2e009c71a82bb1d2a0bdc78783031e2208ec7868ea7096a0c2c78a8083099600bc148828918ea073c57b840308160d8478984bf0466055c0c6802301b6010225fce351e0212a42f744b5805e075c0ea8d631e02011c25a423b862e2b42021c0bf06123a9c15d8e95004e38d40178f170086014c6b1823b03aa3c0425ac14100c508ee05f830905763a5402f8f0d00860bdc787830b1e2a0c0c7888f17004e020c2658e3505220a2463a8af70806102420585211e260c6416d823b06b6154c301844509f22d641ca8b8c888b13b45284361861202fc17b8f0f06163c541818f111e2e009c15d8e950106132c71a802f18ea0fd42018409081625cc789852106320c5c786823b06b6154c57d84f916b20e5437185388477132c1448c7508d611b4301818d071608ec032851d03ae358a041ce350522060c0c3805701060c6c1b091d108063c34789810b004611141aa844307a20ef41c589a50122220a222c0d90081019e25a86ba804f009c033436181060c6c17042bb861202fc17b8f0f15ee02fc18483031e220c2c78a82f71e1e100c15d8f1280cf0c2405f830b1e2a0bdc7878e9500ce100c78983031e220aee1b0830d062e3c34261804d077a0aec6d686be86c30c2405f82f70a423c3a0d0c55106320d4a079c48f091213d2033c0bf06120bdc57b8f0e804f0c2405f8f1700ce0c0c788828918ea0c2c78a82f71e1e009c78984031a1e068453b846b0889009e18480bf1e2e0d8403380f3097e009c1dd8d3b0a2b0ef478645118812272a25fc309017e0a2e1c48f1a81e70c2405f85631e35009e1ae80bf0612358c01380f303aa3a9c78090c3018a199433686dd0c6a0d940058bea81e7132c1848303017e3c441448c7506163c5417b8f0f01e642a427b850f0aa2154c265829114a2126430185d10dfa0d2c22240f3817e0c246b180f316b1019e1848303017e3c441858f1505ee3c3c1c183ab1e363c4c2b180671ac60b3c78683bd05160d8474a428b85ee0c2405f8f0f0516120e186852086c300ec02981d700e90a2e17b8309017e3c3c261804d05761aec314836101eb0fd457b4067861202fc1818f1105ee3c3c0338c451e19019e1c1830b061202fc78a83ab1e363c4c2b18309017e31c403340f3861202fc789856318e20c0c78882f71e1e44840338f0c817f0c2c05f80f501e630d207ac30b05ee0a2c05f80f50dbe305c7208e3f209e0ea41c18e431c7a158c03340f581ea03cc72082691a6903ce15383af09623d0205fc6df05160bdc18580bf01ea03cc24e8e3f0752390c1438e3c817f0c2c17b828b0c6e1b7c07980bf090638f2079c49d186a0ebc1d68f43050e3ce205fc28b061638fc03ec40315ed019e1de804700620c0c17b90c30cca19b431186dd00fa18d415c82b506ca0b3403384bf01e6051c05f831089072bf43754287877a12ec14385ab0712158c28a800b05721aec31186b70e5e1c7424185110afd1b7e145830305ee0c2c31b86df05623ccc8e58e3a8dbf38dc8e58f208c6f3cac8e58e388563448418b90110022004c8f482c485170c0c17b828b00260ac431b901109623c8c79a91211e5918de18582f706062d041458013056218dc1c1802f20221b7c38a9121172e3cda38ac383172e3c9236fc02f1735192e2b18aac8c6f404431b83a91e3e3cc48908f288c6f2e7c79945158ac612ec25283bd0b560d9436f86dd0c4a1cec82342b18c962d0431b83a9050e0a2c00983830e16199433586670dba1cbc312871516ba03c42b18b8d0a2a0ac41b24b5da0263cea38ac4a51709) (ReplayFast.packedGroup 6 0x32e065814700d504e62668a32801f003c09c478f801e44f2222c00f08891e36007880a82df003c0b74787801e2de221fc00f087d056600781588f07003c513477f801e29423bcc00f21e11dde0078ae88387003c0e14773801e2d123b7c00f23251db600791828ed7003c6494767801e45d229ac00f0a691d96007912c8eb3003c4e3474f801e402a38fc00f20191c5e00790028047003c0114499801e126223cc5db08f11a1e01a85651559159e2b3812688d312243434281833e0a021c6c39908d10bb61c682ec8e1b109c3b246fb8c1646520d0c5270341046619681188c97166c32546f98a622ce2345c19f0edd18ae22c868a826304c431544a18c2e1282016c02d193d1bde0168cea8deb00b45fe46cb805a33ba364c02d19a51a9e0168ce88d4b00b4678468f801e42d20cbc1970e2d1a1e24792668c97123c91a463d8c1648a2313c3a110c1183e12486868c1b3c640138dd48ba302bc80e428183f60a022a7c4d906e914560c88435028a48fa27ec4cb03ae428224bcb4d24da263224ac9f71c5912467718eeb20fa38a2245c60b242e09ea234c39d07123e62223c399072e0e147ce43fd9b8a3b0c1848ede87cb27fc445881a84f32dac13c43758c2a4862197c619218107c629381f0864f1a9c31e874e85271a3c33341f1836607c2147c59904850a366568e051f1a0bdc6fa428b8a5e155a131c6370aad04462fc832a8147082413140218376476200bc24f2209003e1468293001e008400b83b10ded005e010801706ea0a2a010c28f0526005c1e8817b001e48c42f5847306ea0a343c887dd07d20ec40514017801e0a3414983b1064e1e6424a84910916125c3c6800f00420a3400b82930f9a04840888fed1cba0e1472d4327801e2e6c3c143118ed23ac2159c883073a0e1c7bc429185660d92145c3e707c90a0e1a9835b014b02bc195400f801e02943dd400f8d92003a0d0c61503fa153a052c00f03421e0c3d884430d062ee43dc87970f661dcc1658091014906863d287c10c361e0c22187b10f721f0c3df87970a2e1f1416587b30ba245e43cd84fd0ee502961478291052637dc1de8dfc801f003c3d840a3864e1f3a007c28f0f6e48c4148829307a206042f9841b08921e5c3db828b0146029428a92310bd60a3c14983d102f611d4091875906ea10740d0831103220cb41378283051a0a441658b7b001e1bfc352832f049a1db2197c7e121b21f7a052c28f246217e4148829307a2061c19581810be6106c3ac826f0b120dd420e87950f1e1e1c3c9860d0a4a490c3bf40a3851e1edc91885f905220a4c1e88187065606042f9841b0eb209bc0bd81230bd60dd4894828b083a1e5c05184750d060cb4325832f0f1e1e1c3b3819301490cbe3db828f05260f440bd80a30c9648c42f58475065a1a0c14587970eb209bc0918375225210740c881a1014a0c46147829307a2060414892310be6106c3dc40a5851a0a441658b7b0149068614792310bf20a4414983d1030e0cac3d940a582a2114c141800f0dfe1a9432f80a10ef21dac3b640a385161edc3cb828f246217e4148829307a2061c19581810be6106c3ac826f02460dd420e8283051a111c1c181a10322028c3ee87db0f960cbc1658b7b001e1bd438684690c2e1eaa051c123051a0a441f587d90f920b2c5bd80a3065a0ccc926877681470544229819104de0a0c00786f90df61bfc34486cb0cbe45bc88b80a103661e748578776801f054438f83fd0bca03dc8d583110dce028c052800e83430a0c14682910f221e543c787871762183c0cb8151065e0b2c0d08b7b0e1a1bd431683fd0146029407b862723550f961f287948f071ed43c147c5851e0a4414987c48f6b0f743da47c59f760ef47d447a587c61e0a1dfc151077d1e2e3e28ded071237d237bc3270f150ffe13583ff0d4630da364c3e10f050efe1658271188214a405386c906221bdc1df83fc8edb4acc3d5476585961d923acc28f052644a43d2464b8f0614561ba83e90f810c562cc85c085170a34148883f04360a2c7978dd70eda3c6a145c83f0516145410e8315021a2f1424a84910916125c3c687990eb2086c14682930ea6375478980310c951d660c8841d051a0a441f587d508861f1c3e987d70c0a1d645e7c5af1ff50c5641f828b043a086c3a98375051e0a4c894828d062a3c0228ac21b0a292f1e2cc91848a2b1d4c28a4bc58042005c0904515851a0a3c14985151e252f0e8a99180907f429c3da828b85160e741c3828d05261d7c10d8f3e85170a34149875f04360a34149828b1e250bb601c84af05da410c5ea472b907e1caa32ec5990cb9130e2f985e90b8106e626181b897730a3c148852f06960c8a5d8c4570f0d2e6e14682930761294e70b8d9d018a3be23e8c0912219174629d828f052202e4195444f8b3231da1bac59724610c9e1f583e1064e1f442cb87cc864f0f8491887cc863b02e480b4139890a123c273844e817f02fc18e8bb902720c7405f8bb106ea2274568901d00ee22745cd85d10ab618742f481e722ba307c172841706d61dea09cc31d017e2ec48038327173604e403b8a530a592ee65768076976302fc18e913b215e3334860861d24152e9e8818b9fa2a644125cdcd3b227643722e8c0770c322bb482440bf80ee174466684fb017e27c44f789d1129e27d45aecb5d0a8e)) (q (ReplayFast.packedGroup 6 0x11845f5cbeb03bd30a645f855906a21b34290821d065a11841238a7f0ef624c40c490ed0f6a2e1e0d1917d11ed24c62038b87077122fe12e800e8abb02a40f5445b88b634941778d2e88b70c241788d8e885b02140f5431388c210b46304189a34212142438085126242bc0f5400f84be22fc0c4855d0aa216e42768619001e0d3c13a90af18621f542908a5f125e1e1c0088c292022089a0c4c55d117e06242a8834f043a16e42768619001e05fc3ea852116ce14343c3801300321ddc614901123a231ac5ce822708b5062645f855d22ba154427e90af069e33340f5850d0faa062418948bf8c32339c2ab455d8aba0382189c06d0625157645f855d199a0c4c926806c98d748cc03681890fc124be497890a8abb18642ae48bf8c3222fa630c8af07ce012a62dc1bb215d314e56884c912720b02624c209230130266048938988f1f2c49c8036988708443ac4c4181b603640c64a7994f2180a619c205243606a2618c55115da2f6c1ea455d99ce15723eccde706163df228cc51903611f5e10f8015107d072e0d981cb02a61f5a3cec79d010501d63ec80748bef27d44f78435129d06160c285f698531a0c2244bcb940e231c1f08a0c94ef03ec090440787720ed4203844890671f6453b469990661a6424c47cd9bbe082c6e9459f8aca1f3226bc59f09ad04ce0998bca984f03ec08383b4984b0e743a94c178e3e1d3c5bf492f87c22c4a222c4450b811ebe49787ae889f09642274c0d93de0c4e18988b898132b445ef4c0594fe4a7c568808298072c5c58e8983086a2c5c84a8ac897fb020c53f4ba195a24a7a1e5c3cb07692dfe26385a4950b2a1448c88df049623da561d18918ed296e5d08b7f1586488c52d44978f6a125a542cc330492093c5424bfb92162c5c5f9c3eb16352fbe943890c908f211c6ad4beb95a24a9a494c92911821d6c47c48c19182479a474c8f9244623a25bdc145029234ca579cb7b15e52f6e0c3823303f12f568a6807897a716741224bcb86de0f425e2d0a922fd2ef65a28e869773132c3ef4b9d8fc20ed2596c1f703b52c3610b821d02152c16264869895f317f40c483d495e304740114aef881a2e722dfd0b90b7e16640e84a8b8b2a07420c5c019165905fe0bf818b01b9273600c8a8a90b309244e64835928e1dea3f5c7eb049220d241cc8590fea092441c4a8b80222a2a53cc45d0b3e12621ecc3d911fa2bbc1f08af094e729e458643d987b20f9c1ee8af8920729cc4818b0497631f841d94ba587720ed4224836b14fd2e6e0a481451a892dee84681451a312de66f28ddb05e637825b6c78724b12bce8468d1e918323045794b69a55a39ba5abcdab1b6e0bbc6d74af3849a29c2549caf3126609245494b45873e0e841cd8fa28b4304e4162459d8b42167424c4b3982b21062285c50b0c052cb600e813a8f8b1f145694903849a240a50bc0810175235e50b824911ad18062f886010aad2bee38f8bca95d340042b94ae7828635ea54ec521116d29e68e18a78951b09245464a9987c62b5a545c01b0f0529de09d818c94db00e4257914094a312140e84a4784ae3042519ca2b119a093c5234a2d8fae0742513c0fd0045191e323919093ff056420b40e382fe062c07144138f0e104a4fec5eb0bf2156a128c50504a103c60788c9c81af2a648df80d68bef17dc20c49fb895212b474649c78e3e0f424e0c50f03d51b7e01886de87e70fcc1f649ad8dde0fb24cdc597246505a628281688e571e1c20c4479894a176c395847892af173c0f547bb877a03c42b191df0f75137623f857909b923fe238846f02f64632460c249049e2a3a45fc34f204d174e30c84f321810b6e16d85d3177a0caa445c05b00ae0632441c0850319218e279886184ba170a425c1f72541017625481aa8093012402e4139809204e241fc04914590d0e024834290670124536480b80922a723f0c04914ed1f7e0248ae68fbb012457d47db80922f6a2b7c0490add041e02481068ecb01243b247d98092381a3ebc04921391f56024906c81f7012407d46038092180a0c6c04903191f4e0ca8bd321590f6648183d911fd1f463e887d313fa0f844fd47d387ce218a3e8c8bd117e0f6446047cf8efe17023e6c49f0b0647cc27047b5935a1ed23e5c05303ae438222cc48f091213da189c3e113d5012622c831300911f2601591128f8f20cc1ec83e712211f1656783e111ed1f0e5978b2d07c2243a3a5c02b0e951f0618487688f7f132c27b44218842255a3ddc3bd20a91ee60188aac8f6f12b4425445f84922a2a22dd05d12420f9c5ab445988be116422d87b516e22da4215899c8f6b1ed44d1842113351ed6211843516d91ece31a802888bf117c22d87b305be1ed23cdc0470f351ece3d987b58f6a303417a8ce28f6b0c2c1798bfa8f67121c22d845f05c240cc3d98cb306162fca3d9c305060e30320f7c0a10a5207ec0f747b18bf217b42e047ab8862068a3d2c1fb13811e764698bde8f370ef40a180f107de1ba431186dd23c51e661858eca8f2f165c2e047958a2e1532271c42b09c51e4e0c9843d0fa11e461b583d08e1b02444cb45b1a23e1c3202ec05d17491526048900e89cb02dc01144e382a23fa481a9104845f0314015822f21850006000800b022d1336221847302f6052a23bc4e508ee138a014c02923a5051e2a485b109c9) (ReplayFast.packedGroup 6 0x142409889e5076e428427e8595170a02fc560807721621f2a1dbc0770262079c4f280bf15822e3c01d82750a12084446a915d06c216644748c4102b646141a9831d010e104489483b70fa108460988361106e01dc2848361026202fc46a915d13ca2b04405853912e644ec2fc8ffb06a61d343a7823f007608441ec480b93ca04c405f8ac103ce01dc284836122ba2e3c01d880b0e9a3fec17192650f95202e27d84b3043e084446243d997be0f62284c131017e23548ae807713ca0d84440890303d6124c516850f0a12087445b80d906560d4c59b85971015240e09880bf00ee27941b08ac11206499429089a693ef00e44fb49a7844e10744fa89f1129e274430385172009240e12380770f97269c3e584069103097c09880bf17be1e0a405c8bd21321d7c42b478393d627cc1f188b88bcb10f42e688ca87b322f41ed413193ca457457689e307fa2d14098807716b20cb446a836119ba1484287834d03d606744b987830076170c26c84fd17be21244a383d9120622045c587331016145c2f2910096b304c44f2887f120d04c65ac85a7043a04c25acc9e513c60ff4576915d00ee0874290850f069a20d25a2c31723d2328a59bc61b0b792bb630089e495d32be453c4ac1a2b22a724d2ceb1134a1d4a4f1c9e3223a373a55eccbf13ee06a2098c2170261278e17789e2826321243a9813093c70bdc6e0485990b2278a518cc19042923160f388c48ecf16643b34a2d891a121c27b4a1f963628061f1890a934f03644d3840693ef00c401a8daa934f0cb406d81a315b225e455e8a9e8e3346640984335866a2c5a33ec7190cf926968398ec09207269c4d283e1114d12564fb849507423be246ec8dd1d7a16ac76048fb8ee60ca229ac53503f11d3e46a874f171e287c3c148e9846e087a326c64d0edd23160e384989187466476448bd87720ed4221838089bb127c26e468783361a1a405c43311d11cde21e8ac088d3124c23442db8a660b6a38ac4030752121c172801d09120dfa1ffc42b07fd05b61ca816c8d0f149c59b4287893e0a1a341c275101503b613780ec80c700ac0314605801e4052193c1fb064d113e30e8156888b10cc39b4361801e01da17dc31311d2269a173c2e705f62d62173cf6705ce3dba09ac397026906065a2871482ff05fc60a4135873a2ef2098cecd1d4e1a1c711400f8d0604c4007844f06c104c6007860506c218640c3817b030204d42a887dd026209cc676915d16ce143440584448c0b0d84007860511330964120413586c2003c2cc86050262139c52a825902691e763ce8a7e8f9710cc21889928e3f2f1427c465d8762230a302c00f06c2113c302800f06c2166430c82730aa2180c2b7850d0eed18161b08619001e15642ad84ed188518063008dcf211e371a300c6011d8a0c24774460186060bf476542f9a3323ac20bfc17f05f20bfc7a94361826220ba1a7ca0113b6093c45e4131801e095c09841738c0a05ca098c00f0cba0d3c0078c5b23fe0d840988ba123b104c662d87cb09d213bc098871703d2167491b8498869f2ba4070834f001e078c629929e882b106c1d4872a83132d4c48d824f15b105fe7b78f4d060a3daa007c41501c20d3c0c4852111f6003c0ed8ad10aa60cb4676817f113213bc6188a7f0ef64a9c3c886990be6079c5168011202211241138b1717e628c220ac18911f613bc2748c31082a328c53f877b02661c5c0f48499087e48aa20ac07100de13bc2748361118a0d3c4f08089058e27f438b83770e3d0d463f083d2831323ec00781e30ab2462447d8c3100e206240f28aed22d90626618800f11f60d4430086cd0ab20cb403780db01b207740c481d10a42123482981eb031a062c8768449044e24a420a48e7849e092e12588e6898313044814c31801e23ec574c4f315d1117e22f892498532a0448a824915a530567bd8f5105f63daa082c10503192fae2fb8b7f93de068c4eb4415882a2c5a47dc8fb105d28c649288ed1256163c45248fba16223ec2768b7f01c2154c44c817f001e28c43ebd011054e1f5a5cfc61908892e1e9048c6896ff42c447d826914612abe30c85c09463003c4f288e514623fea52dcd73061235ea528cffb17f524c675b89019d620bf46df48fb905e003c561485990b2231a474c439087a2e42465c195083d1ed671382f71b49107e3058c148207259424c400f9196040c0ec81d5215e13bc27484f30d06003c070817f19da2264196834f0aa6091c10e88e9209e4044008801323a207ac3da8791083d23a63bd83b9173a0ed4224849906d61ed2203cb4d131a2b4c5cf84068207232c341810301c233b41a788e923122faa0c4c189091a121c8f2418983d6004c00c8a512021040e47488cb03a642bc341800f048e08742ac832d069e036c06c86cd0c02148408191a10312121c0c681eb031643b420fc41f12d623ea20fcb6f083e296a47dc19d15a609f434d8693169a101e4c69103155d040e3bd8407076a24c40c6810324bd23a612e88cb8d06003c4f748bfa542006493447b5892614345bf860288271f84209471f8e3e0f4a20ac46114fe1dec5c3841d0f6a0dac20a400f801e22fc0ec80e1069e0cb46768cb503aa42bc27784e909e6091c8b3852108c21dec4b284990a1a43b43da81a322fa240447d88e9119522fe61480e1069e33b445f800f2312))))) (q (q (q (ReplayFast.packedGroup 6 0xe141cc8fcc827304e41634719876e1c6222dc45b17090b5e35a807f05ad2f3e080821e978b003c1a948e796a6239c56c4bbd895e41aa5d4c05f00452e86938925a973f10bc0cb4831816a20c220dcbcf05190c1e20d82f71f110c161838df11c320c147094307973e3e941838fe0973f0c2c1848f9e972f106c70c4659893e19625c7c9f10a2e27d2410c9e713e2253c41089e4941310ac21a8a08878f2e741e34b859b0635fc17b8d2096d706ec89d45a59aa2031c6e043c7878e0ee42d283b491432dac45046998be61a622b8c87b0ae22ba24dad147136a2dda55bcd951c1a031477545cb8b9a172c55b40cf833e432c06749b5a28e26d42198baa8b4b112420285a496f703146d84a1783ea285a3cdc3cd1d7901a631a800b00d115ee251857b09c11d9e1c5879a8a6f09643b342bd8a6e0af25b7c25700a128de20e82268cab064c32a44158f0e10521ffc19507fd235e46b8a3696d309cc87149e3828a052469f4843837624e219ec92909820cf43d641ff83fe210a43dc5eb13c510de21b804a90ef473c2d785b51fad20262ce81c2882721ec404842b10ed0616247818508252d964c6898907c2228a5b1cfd30b563f3a05bd02111a602da47fcb63075223fa5b1c3cf07a217ac8834a0f806a00c46d8436f86de2c32411c823141d2d6e80c8dcc96b32d6477a476f837a1dba5accd5b079a3b425abc76f03a12d160ec8050966f00548854b0390ca2b241008b188ae315c41e7437386e62c3257ac15906a929d612e8050946b4664711438183aa1efa161c3b114ea0e0205aca35016a02e41614af182fa11ca53aca7507712bb64b991fe95bf2b7c71647738ee63fd419f833b10dd2bae56c8b5103fa292256fcd41018a36ca3fac9330fea080447e4ac18286228a54ac9c707b529960d28890948f44ec29c835690632bdc18e46cf959a2cc41008868866b1b3c19a833b106127b652388d29393205c4eb820113e126ee69d902b182121469558ba8864b18543e940b7864a0c8c05b885089cb1da476640b3816613924a8c05706511dce7fb8b1889af1dcc1ab431ba5320d5a15ec2bd09ad021e043831a8d0f3cbc1788dd6888f21d419f8b508873272445c89f113ae1a1c4dd4437886e10ec21c89f8886f256c21b895085f7111c17d438d8bd627b217dc38d1f460e1c7ed404b85f6012a383c0110e0d27b62f985f914f1034604880d093c717cc2fc85fd14f1106e17883091f810a2e145855886ab1e1c20d428b85160d52441c0c5084902060408882937f141486b424d849a2992164c2c90b8926f654a824915e926b64328ac903f628ea18dc31b0319117e22f8ade93032b6448d8249150d25a66d280c71c5124be9448ad2916721cc12787ee8bc317844b488a1049a26023ffc8a3131a0fac4c847c7925e1f1c18383091ef51f1e6f283051bc1108656f87ff16dd0f2621a84208503076c140434387d62d32140c343231231dc43f834323121b343e3862b18ee18741a18280878f0ed41e483c68503003c4f289f313ae205c4dd894f0122184414086a30c8230ec19683331166279a497cf531ea20c2c6ec452b851e42c21a1c7c70a560d0c8c28599216114ae49787c7068613b4808803f002a18743e784930a5614343ee8c3c925f0d0c49789a783ce2e7a497c9e5001e240c483443f8b2e46121a1c7c7087e12c42e78b2509f242a43ac84c7054640441a1801312ad10fe43f87c7087e0d2c29088189213242c53d8ac90c1e2c6a40ccffb13c905ee1ed84c9098e2c148f083cf15d205ec2028472868718741a181f902fa11cc22185d4887f1f1c30e800f2092239440c89a486a32c1424c843f06a1240e4de88168f8f20bc30c8797181914765ef851c8f871f1c3e148e389621b5223cc38f08f10b9e1738f5311c63d323ccc01b0f3123566ba81431c95223e22190788527346c5eb8d5884ab095414981ac911714342ea488193d222e41f489f2904327d486c89ec866f003c19b4815801e0d52405c329016e4382092d087024a3ada3f2c9e5102e0cf44f747d189861f72296c7e51042093c40a43c7876a0ee41e3852c8f972dec84245a58c0604e42d247998032056c4454587820208522c0c6af0b5626b228ec51d07a911ee2c3847b0b011e4608f8af089a740ac80383cf07a2134c28e475d896226fa0c0c28d0742141a09ac135030104663ae8119111e3e841818dee8e9f2bac51b8b0324462a92371cadd11f20f8c571469982b2106a2cac2730202450a082c02302030404082450b8c362422284c5990b79141e5ab8b6905ee0c2472b441197c6124c5ad42e985d20b921fec92716c60f8c5b943d987b237043cc8ec687b30f6418283071b9d0f6677b83091b950ede4f183fc86c31b8c1dc42e98a0e142a098c4a31ccd04467628eeb074e38a2071c92f162d01d6868869880a30144098826922ca46848ae848719ce27340f5405180ee04c45b2836100ea45948ae88d52342121c028912b01c60b941718791172d038e8d0848700a244ac06c803d01c607ac13a89cd188217b495c815a81c70d4c088916c80eb20bc03b8c1f01c604c401e81a500e908461db82e90422373a174c30305d237121dbcdc71dae0bdc77442eb9b7e0c0c75f421185d63b7a098c13106c220dc108850900ee27941b083b70a7225cc89d85f9116e46141a943b78422) (q (ReplayFast.packedGroup 6 0x2bfa343cdd71e5e1a1c36f468583ae01422fec4a30086476a2f8c4a3008631522eac63b207d17461348f1a8a7b430c157866708fa1d8a29ac5cd0e1d14662b185651e7911c6254851888bf12c43df444583ba0142216c031239240f2212c05105520772211d13b14c1106e23884730c3a0d5a1a9c81506a50ff60eb913a86ef1664898431b8a4a0cc43ca41a180a203820acc2730e9904ce5e18c3680db0144038813309e240440ac806d159103ce0fe8685034101b6079815901c605641bb806d065a014407981d703b2136449c831b2276117c1fe8379001e2a3449343fd94260924467437983fa068439c90c882b30144079806d026613c40ec8159001e0d4c29985ed0f9d0566028807100de075c099806d001e03cc1a983fd03b20de401b8227098611240ac90ec86ef01b402881d700de076418d83771ff60ff643e8cdd06f10dde02881d903ae04cc18d83770f620de657680a486ef01b418d8051061a076405e82cf0ed237647a58031084a3d4a18dc06d01e62f12121c4ad095e3d52036c0f30266090c666924d153a01b407142e7895a06ac161c66b0e5e160c8cf85631e61090e028813303b21ec4028813304861c0401b82c306ee2bf2161c4f109d627842e8424380a2076409980510e2e02243d885d082f746647a84133826601440eb800f01e605ec1a9913b04d2076412191ff061a02f4052801f0585090e02881d7001e03cc0bd8353227604cc186826903b202f41678ffb04860b0e75f8eb11b7e3ad401c8424826701440eb800f01e605ec1a9913b04d21ae40ec91fd058644ec052801f076e04ca0bdc26901e601440ec800f02f60c6c19a8f4d0a420b9c3b4431b82f609a402881d703b244ec46288e50487003c93d417b81e601440eb81d909b205ec89d80af06360ca42fc8523003e0de4926824286f3003c260892901ae11142f0431b82f601440eb913b03b20b0e6238a8482f709a40798ccd153a04ce94f892882430e8c8cc40f3801e17f407986b90eda0d34666826900a207640eb842302f603641a681a500a201bc0388121026609d40f28c27004504ce028834d01b2048409981a5093614842168955184e20cc45e822107fa0e0c113841b051a0eac0d5821b0cca19ac338872f0b06467c2b18e9703723c7a099c485069a1484196800f127204cc38b81e50a7a0b0c2f5831b099a10741bc892901ae106c3a781fd11ad0de60078ffb24f50b0e57c91630baa0de2090c52100a201bc03883db1272048483f85eb0bd22ce4443412195f2014403780710896048434c83ce824306940388107024230f20bdc76d069a17f400780f30d7213d491e82c30bd20c6c447817a8587003c2fe84f5098e03cc3b680d900a2075c29a923d069a148421186b9199a09a4037807105860de42f88ae886f3003c301846b044e49ea161c00f01e62554301846b1672089c161837905f61dd24aac28919f60f6a2fec76d04d201440ec84eb09e2186c1a6800f063603648d4805100e201bc0d285fd0a42255438b81e912b31dfc8c24955820e2bd422545fd8c361f3c0f48023247617f4613495181f62f3a3b6c9d9001e13ec3b6801d0d72069483a81ea8edb01c43b68894918b3ac449887688847231400784fb03b209a42114943a3323b32462c34d04d222fe29083b6884742f418843c9879225645068a0506d628221e4c3c9086a108c503836b14150f264aa895b06d60f2240bc00f102d21f62648bb2899b110c1b584cd08e617cc8f6484b89e60f6a410c02b230d1fe6608895103a10ce658c886506722c3a059c0b300aa0caa05dc04f01751b8e5ce88bc8da301548a2461fa05629fa2aec993084e260a20ac8cd16121fba1b9c9431ab909be137826b14dd091647b8a99159d071e77b8edb050a372a06fc0df038e292c8ff81cd046b0edc4f241cd801e1fe446f887c81bf071c525825f042e47fc676800f01be187c1a98235054a07348084235a3fe004400992a103d62d9c052848d0c06168c16341cd890a121c15081eb0032073404182450da21b8a06fccb5001e037c2ae848d090e0a8c20a8820838f292c12f8217001e29940f28cb519da187c0f381c7008212cc2ce82451096231445f864c838f079c0078a650c3e33b465a8a4b04be157489d853b046a071c3018a4f089211341b98786949f29943bd8a4b04be079c2ae913b046a003c532861f0a76180c0e38ced196a0dcc5d8849886e70a8483b83730c99250e0a18e2e8cf7250c33d911493170dac24b4427887a109c4c54a4b843a02a2511ca2303fa2a821fec3fd1496293c1f188ce94970ff452546e38bf202921fec00f07fa07f437140a984ba02a40ea800f0d72157406f913b174a07ac0099012974b2e943bd455d81c2003c1a9860514ca15725efc00f122e0cec48a46d18da24042054c0a901c12c361d08934878f2b544c78b43132e2d421b7c3a9055507de4c8898907c6228a054c0a91122069405681df04ba33b465a800f0c3e2c3469d877b03ee097412b83c712ca1dac150836f0edd2f5e2a28204961b02a444881a504ba079c67681df0ef64a9c53f887b026612cc150876e917f1f8458640a983be27b412b8cb523fe22fc0528bc5034a03743ef80a920a121464288b06911715bc445860286c30d8457b48df88b6050c283412f894a127477e412b8256244409788de970b) (ReplayFast.packedGroup 6 0x1da46ec408d827a2b6409e897923aa04f4564813d011a25e20a6c1a5088628a2046c14d001e04f456a85170c0e23dc0c88a2b0a4e09c43d48a9f123e17340a7816321ca1d5c3a8873f021e023438986930cb6460493592651596115c62585670e3504f60a6800f02ea066c0b9927f24ee093c575829b24fa1d14351869d0e7e49ec21e9265067629145588b27029e1f4c09e8c4a867707f448f8a1c85370534007817502e649dc1f5926a82e705340078aeb02e649ac93d84310c1605d40cd883704ba0cec558898f0b9a053c14d90bb0a2a082410f8241021a49341968196853710c414d81a32102232a19dc33b03fa145c4af8535143905ce1e1814d001e05cc036883709d6076c0d9815300da069465a8bc70fbd0f0e0a6800f04ba20da0b9c14d001e20dc12e817282eb23340fe891682e70534007883703c601bc0ee861b0b8a142c545414d9372240c431814c82af05c40ba414d829a049c0ab8a42824f0534093817303f629220b9c12710e9055e0ab9088829b2b640a6812715a5055e1f58414829b118428291c4824f26b4093885512f21cdc54f4127920626e443184d1108a201c0ca8903137226b421e88290ee2182c30e9089082a093c00b87d302e61a8c34d810f0af2195c3498157029a46044338127078513460fd85051492134450e45059206218c4dc41738c2244140b9869f0bc61d2413184d90b6d134620a89ad2112093c0cf81fb25661a8c32b879312bd11961a98558832706440c981950fd90fc6056876a87a30f4c1e884d105890a6e95a829b16910d0648a87ef0682245a1b8c96b1696185c56b416f82de18543058b7482df2b843038ae4817f2ebc10f40a99d1a001c73187c11b71001e054800680d70dc40b74007817e16a46a38db908ca12c41518383202200440038505008e01147348e1f09920b1c12884f5077639542d3814900d60fc437786328a0b02fc2d48d471b724134232c007017a031c1ad8e7a81533a3405f8db908ca430c3328623096240440098011054616a46a38c2d0a0a39c42b9890b029239540548e33018a21922b9c0bf0b52351c181830b1cf63a1c43e83a9088639a474082e1008e0ef418682b488cb02fc6dc89fb096216a46a380070f7e387c232894f01222792282ce8d017e36e42d48d47045e38ca05fc0bf1b7110b659d8b130a2e2cfa0b4c03d221d02fe05f8e7b1d16001c74683030bbd02fe0188e8b09463a3486186650cda19a433386b50c761ca4312859b1cd23a3474584a3176e1514719404385ee01fc86181690a0a0bdc216842b21ad001e6dc8e8d000e1f0473140079c6636e40038d4713f6031402192831cd1010e7198e8d1b72001c6a3822f1ce214fc06290c30cd219fc10281ed001e0ac473d83031359001e2d48e8b000e014c70f853f09460574392866f207a36e2003c0071cd2172c01e800f00e5001e71980bf0b523a2c021889d0ed2398c74685590ae6098c15883531ce20c344d487270e5a1ad4337800720ad010e02185d11cc5010e2d48e8b094614fc7468db90b660bdc73d8e71056239a402190c28ba336e41848e8c8b97398c2d48e8b0a7e29b22d9c3031d1916a674682691cc632fc33686b1007216a48388e7a8b5316a41348e628b5301b403b81d703b2387c72a8cbf0cca19c459b8cb90b5239a40db81b903da08841118a3100f516a665f86650d6a0b3c6668e71061a36e48dd8e8c80ef01b403b459b8562369c7384503818e1d82131c61d04c514062cd8b6c85db3d4c7b38f7705da3c22245c5cb0915117e05a9158820b4804044810487870644873418b831602021d8c56307850e3645c83dd13d50d1e39a83b085fb45643fc42a9871a0f3a090cdd91bce04846f0429983a60142128c1d508bd07ce1108252826312b4837407b80f600c46eb407b80f63a641288f45097a07cc79b8eaf02621d1a128c07b1d320aa46b8804503e63cdc1288f1b095e0a6466180cd1d5d0aa615485d0853307cc14c8f36855307cc79b82990ed109461288383209d094675781f31e6e094478d919905330bf46eb425184d201ec74c8d71008a07cc79b80cd105a3d1a0f9ceaf1e8e07cc33290c31bad07ce1288f2f03e601ec74c8671036e311479242519bae3d1c25480312186199433686690d6a18ec3948da683e73d1c2548dd7004e430c33686690c761ca40f98f2f04a21b7a0f9cf4700f63a646eb90c30cca188c62285211e4a0c34496407b85323d14757807b0a8a3d1a03dcf4703e60a647a283471e4a17f46b8803d00f602f4154434780f63abc1a38d71018a375a1a3c1f300be01ec05e909e83e73c6c3e08dd680f70a647a28eaf1e8e0d1c6b881b3190a320402881d31e16375c2a284a300620fec013853d055e19b433485b30b521404281863b0cfe179c0498bd70cf201ec0f94347990601841a3829903c6292c7a28eaf22963c9456891db0cce1894336863500d63d1c2a2887108ee15641f5834b10dd0d1e14c8f451d5e452c79291db0cd219fc46981ed17ae3d1a14ccdd700620a6433681a885333abc6eb86851ae2031431a82990d323c9214cc6d91d5e375c3428d71018a2b4418682991e6e3d1c0138547068d0a6614c8f1b1d5e375c3428d7105623cbc1178f4685333abc6eb86851ae203142578cbf0cda18d431d86b10d0e0a6479b86991e4a017c43e4699808e))) (q (q (ReplayFast.packedGroup 6 0x44142c582471086248208bc08b022e22942ee892b11f2003c49389e511da04b448c825d0b8a0482096c00f124e08843ad8121a1d21a6c95a4117959202340f289e501160924007816f033609f434f86890d361a4c08b825d0b9606942db81210a7206cc0de82290412087c3c8844d186a0c4c1f3817a8243003c29d84cf165a01b40ee41178492066c045800f02de023413e869b0d26045c89d85390a4604842c68b1d025a25d48148994825b440c554412193422ddc8818aba822f0924045800f02de066c13e869b0366183c4d08b7721d22aea047c69f0d361a2434986630459022e58189e5011a14c42f1808b083a023c0dd86f903ce2bb40c181870042054c27484ef0aa61cac2ce888b17a5023e4f285df0c3a0234045841d0a62023c4f285d30bbe098c0a9811713ca174c2ef84650bc60d2c30e808d1252022c20e85310a7e13a409081e70a4212643f0856f030a0bb410f8413018a04b44e69144825b08ac23c8d76822f27942e985df08ca18740468531022e04b2232c4ef04c504b60a987d6822f177c30e808d13ca022c20e8531011f155c0ea8af100f1022e2f185d3011a177c1a5808b03ce023a076c2571085023e04689e50df2061c23284ef1011022e2f385e30bbe0d2c0ac85d3125217bc45287f111f21e1447088ed123a09ac30892b3029e115c05087d30d461a740bb80ed0cae1cfc096893d0116023c310864511da24ac31e81168bdf2b242e989290bce178c2ef834b02b209ac95986a310ca29ec5548983161e04a40a78457014205da2f3c5d31635178e04685310ab618742efcbfb0ba727942e9808c8bbb065447c45d193ca023412d81bb0b32157c87c85951605172e0a9808d160602b44f289510b8f079438b88908b8b054c2e2808d13ca2c0c0d280ad03ca171c4a887168b8f22440464595815a06ec2ca81e50a721c5c59645c5811a2c0c05689e50b8a2dac0dd855f0b2a07941a987171f0917164858ac9049229ea2dbcab9133a440c5b8446584c61192112c19504d61734920843b0fa642b411285c68b671dbc3c745a9896242a22cdc435034515e62cb814a8aeb20c41a942d79c5e0b5c0544573873a0e7c05445678a5e456440545358bb602a21fcc3f90cc9145603680e0859b46cc16683e32381107e2e6860b0a0a091c20f4505a32a058c3a8810d0d26312410f429d853a26f449a45018c5e06e2268c4a909463bea208c00d1f490ec62ed847a851319ac39783b084eb429408a4273895a01a20ecc4a90e9505660c988051141054e13a808d18da056460984ad02a6316413983a10512319c385866d0cd60b24324872f18c646d462b80ef233e1a042d38bbf03b2097a144c159182612b401a90570cd60b243978c6322a246d462b415998da05646338be902a6316410c8c57051215942d587b90732472c632415997ca0a220a9c2470822319c26881590512054c0d9848289a3091c8d4448384d2076a208c4d9048e46bc0a984d9048e06cc0ee8158851310441448b870ed1104613a808c88073f646ca8fd71f5615142fe41138226366a1facdcf018e3ba2089cef7018a385204ac09502250e5606280cd1c150dfe40b881e81bf003c27d80de84e309c424c436f832a321a147c259051d0c1e6a78eb11d663af45fb80470976340a16bc2d7184a388a16bce3105ae38b4183830b1b490c1e0548e3105ae38b42ed8b1c85af38c42448307054a12d400a8e2b1b4a1c541bf90c31c4e0fd433282f705ad0c1e05483a91c56158c2d583830936160c71887430cde430c6d2402780520c0c185800d08220dbc183839505623f3c86283af0e2a3f241c4802721850e56006830b060610441b783071f6243141d787151f5a0e24861830b1f62009e33286dd0436362c013436f86060c2c0068395091e100c1588d871f620dbc7d644039f9e3f246c9836f8e2a00f41b74395872a0c2c00683a10286120c1588fb108063eb2241c303061600347e78fc90807100c1d48575192e03bc01344119fae0ac47d94395872a2df2183ce7705623992014c00d0052382417f8e13060e383c1d2c71507520aac009801508210c1e70d8307091e36d2183c0291c120bfc8e58e12835f12a40d74029801a00a46da82b11bf20c1c70d8c3509520e0c1d783ad1c26383c2ed8563082a1cec3a186dd0cde0d9400281b0860f0eec1de8e0f075a0df424486d4805300341588df9005244ac69682b78286011c2548820805300341588df90706386c38586650cd6188c39780291c1e0ea470985db074a11ec23f85af1bc6120c90a82b71a5a013402881d31b7500a625482c8801b003417782f71be20c1c2548029239636d2014ce1b0e160e84164866d1c1e192431a83a9225634b40a18001005101a601a870b236201a4336448f8952123a183c00d05e60bdc70941f38b5e07ca006c00d1c020c2c7de83071c023d947e185c30b5e13441c183a90f72158c7dc44d19eca16bc8958d8d0292472c5868e6c801b08740064415871220f2006ce01060e0c2c7de8e6d095213447dc83a92256363401781431f860e843c48c97001a002c10b841489a33f0c247c2c90e1510567368f2d01de41121e1cb830016191a19dcc4d0bb90b26335872f0cda00d42b185ef0761010e254804280af015c50b429ba3a20b2203acaf900e909c6247850082eb0cfc1998b2682e7) (ReplayFast.packedGroup 6 0xb442c185dd17f10a7e2e5846a835f00e40168c0b08d60e440d740478d6619bc86340338dea00b6023846b0d9600b437b839906c500b6023846b0d960a7c016839d00650a7e14f86a7074a0fcc364429f87120c82023c2d9054211ac02380338066129418488f3053d0a8615083ef05e20b64023846b05b60c3c2208c2306c70d8c6d68708888311ac02382d905e20fbc15082db061e12d4220870b0cca188c1588cc508ae115415a8d0104d22cf45e6444185b2011c220846a896b335c60e844186c61744385430f875a30d216dc45508a2472c1d283a9183a413c3858cdb0cda1bc48b442a187de0bc416c804708d60a8466a86ad0dce1b84337870306c6335c8e5870b18390a861f782d9008e11ac22a84510562138457b830f096a0d4c16e82a116c21154228844085430d4c16d830f05520a844e344b58562177c2b5430f88aa413c89584b519f20c3c5e445dfa2c617ac266456b808e148422a834b0859138635f86bb0cde18a438286ad06c633cc38591cb184111065cc89ab0a2e02445ca800f11110fbe235804705b20bc464d85e506423284185807d19490c8601881af835e1ab2178c3f3008d0b66235838305b20bc41ce8321186a3292178c383008e11ac178839d07de472c1f98c9b0e62124c5f18013255d0fce22b91bb1b5a1b121f7c383073a0e8422b8c1b209e0e94895856b183a1bcc1fc91da85e30bc41ce85de85e30e0c8e583a105e10c3e8d98cc085e312d461042d9873211aa023c2f1196211ac22082d91996011c5ec82b51a2212c418742b588aa11442d583f30da5011e1788cb108820b64665846b08ae11542288047056a1aec37783ed07de16ac0a18d1117ca30aa220c46b07420e6461591cb1a0d0b661788cb10562338423582d917b20c3c2588d1107f6199435a86dd0d561ab417a8cfd22560ea4683430f85e2468465842d985e232c403f846b08ae114c22a8451061e126c2588d110b560fb437486ef0d6a1c8416c847d09c10c3e22a8451061e33f42558c2b02860fbc376870308822d5468344ab875a1b52187c30f054e30aa178c46b095600cc1ce85e705e234446708603199617f431c8cfc8c0711ac2f38d11073a11542288be70d521abc31186ef05de0fb45ec85af168a323a2fec45708a6132418b82c116460dac58f436386160d8a2f7c39d08d5179e1ce85808bcb020c62e458188aa11442c0444188a6114417a84408787050c1e142f185e21aac3608c4e8bc721ec8b145df871232822c0c58117cd17762b087308ba712b416445d18cde1c222e5c39d1a09171e3d289dc88d7171c68b426186a6144423582608b8f303c2e385ca85df115c22a8b3c85a30bbc16845c7981e174422b84550ba6333c02385c72185174e2e886a5056233941178c6e8ba32f7460785d10b9732dc18485ca8ba3303c35282691a2a174467282b1199e1b5c1fd45d1981e0bdc2e5c08318dd171e35e82b48b6f176c1cc87b6895f26942db84af1bb21d4c1ce8de6895f296c06285c5095e1f049418f5a8b6f05cc2db80c50ed217167a98f4909524a0a2dbc7691ae509b6036889104d916860c6821e81a7067c069459d8c3a155a1f2c85707ca07b4025459588b2164c557458d8c6e156a024c04923a1012e02589e889b7089c041404b801e2cc45668a3f09b60614025890f049229f2025c19d00962c4430a92b50d461a74389873f0cb62e444b18abe89b70614007858d1622136c8f5893289b70a7426d8937114e23bc28b85e489b7066c95a869d0e7e261c26d8aab166a10f437d458d815a069412e85c7020203ec10f45878c0e45ea0c2c1bb04ae06121a7c247069e210c14e456f895243540d6455f8c4e217405445399a7a351468c80431a81054e0ef89ed03c5037e0a980de8a47054c2c344cf82a629da0c5c153031502060a980808553054c154447982a6292a09cc153027111960a986e288bb054c445408782a6021a1a8c15306a1104e0a9879885d3054c174433782a6309a080c15302010cd60a98a7885db054c5ce426d82a62ee2130c1530b4101260a98048847f054c41f422d82a61172115c1530fc108a60a9893e8323054c3ed418d82a615ba083c153020d05ee0a987648297054c3ea40fb82a603ea096c1530c0504860a9818c822f052c1b5889a81db156427989d68147005408f8c3c81170cdc19a4083822e020c2e88a7a8107048408b808b001e020c051826d01da06440a7812d14e22a44547915f1512173400b84550d461a6c0bb869321ed04b6090808b001e045c04180a301da06440b789e5011a2dac0dd85390a4604b434986950d3605ec571827d048e06162af859482f709b40bd8ae515b62b742e684570b161c6a0bdc24f256504b6045808d13ca06ec29c85f90146003c08b8121010603b40a782610412095c11f40ed82de2794046899f12f6268c4b689a11332066c5b5824f256611542c5899522d61a6a051c08302422aec1f18ab48107045c04189e5011a03b45344083830a048409681170116003c0b789e5011a05ec4bd819b04fa25b434d81bb01061a4c051417b830a04840968ba702f5061608b89e5011a03b4548417b822e279404680ed14e104b64f2808d048e210c4604121822e022c007816f13ca0234452892711f22384495826b16d6174448e891908ae149447685cd22061a4c34a869b0e36)) (q (ReplayFast.packedGroup 6 0x165c09c4043809e0caa000c00109e62fec089800109e6010c08f880c8087045400084f3010620341c1812709e6010c30e8001101a020c22784ef09d2091c06a82c10c961d6409f855a81ab2034041890b16360f8c5899173027e27f2021c00109e6203404181150226010c0078cb903b6091c06a833b10c9045618981138002020c00084f3101a0454089824709e6000409fc32d01ab2fec227861d001e0564432890b16362c3c4c18ac907c618441b780a104d62c4c06a86a3099a04fc58a815102ed044e279800109de13a40898114824f42f417c41138aa22fec30e853f043e063424c84ff217a044a08ac4f300022fec227861d09de003c237855b08861d643258102822736fc1578ebe80eb3b5476980751c49040e04180b395922c744328b1313062c54587807381420ffa000c4ef000202cc02182a7076e01cc072d13b23fd01ce039800106a6148410840b380e613bc27984e90ef629fc08180b303aa0004072855315da0842072c07309e61dec0598a7f048e0004277800f0ab60cb48e287ff04f21a8c34d869301ca107424b836b068d03962a490951126440c42640b3816601cc27784f309d229fc07281038bf21d64297923481cb13cc0398a7f0166000427784e901ca09a480981db0022040c2a985a10932079c2868b6903a1040e3e58a7f001e08444f08af706da44bc248833d024a1fba072c00109de13a430083b70aa60bb44f040b386c601ce000844f117e113c0398461000213bc1349013054e413c1d4801100260e0c22191d105c20a4c0598ed31c621d9c77840b38f6a050c05987671de612a403440b39daa01d62478ece80e700042778b3306960f641349013054e00448e8807300ea356c76882b71c5901d61858da51a360adc6e140739b9e3bdc6af8e3102be2b02000c0b3089e148427980b30c3a113c03981d50002107431b84ef09d2003c0468bdb03ce108c03c8159093201d404c8183045606341aa8bd304de04ac0fb80bb8f4e0b4416c86ff0c9e05944368867187e2112059c07309e618dc27784e914fe1dec0468bdb03ce040a039c0bb000213cc31b84ef09d2003c22680e5022616341a981150086047c08e828115da02cc039411585da27847fd8507157a05143358691076a02fc0f9828c822713a4277800108921e1c22685eb0aa622dc3728aed13c2010c234857681cb13a427780bb000211243c3844d09e618dc29f826920260a9c1d48013002a009410f80e50aa6187c51881ed150a049461940e5825a089411f40bb800213cc31b84ef0c3a039422180bb04d2404c1538015043e08fc112845c81770004072844309e618742c6846d089e148431b84ef09d2003c0938ffb05020e0c1468bbd0b5e06ac335872f0b06158424c850d03ce07a409680bb066e056c0bd82310241039600084f30c3a1634236844f0c6e13bc274800f209e112c093878710960a0419a822d1272079c0f480bb0a46087c01d84ce80c7050c0724001859e413c1c19013004a13bc13484f309d20d1c000808d03aa13cc31b84ef09d2003c0f38bdb084644ec03c849902fa15b420d92a6800f3f940898d9b1d0a12b41e14001854e087c91784ff022a06a43368649000206a43368649001e001a000cd791c9e37840a18000800f09d40038d9d1c2e0504000c00100c509d62d7831f1a5635040a28274863f16bc0a48918822b14fc18f81a90cda19241c8830b08e22bcc21e811487230e4408a815f087a37944a585af1c390e460a28ae6863f003c29f80a9063e0e446db90251ca50b3e16784f3044e0e5410e83b8872b1dec22785208723176c23842cf8722010c14084f30c6e13bc2748119044e154c1678395068e08ac4f043958232154c279863709de212c1ca84930ae10e5611384ef09d227821c8c4e909de0e4424c850f044d0e462798637072218742d0439187720d8e279877a86bf07b404643498056209a19dc7690b490c861ca83f4819b25a40668b7a863f351469980331a310bc6318835e824f13cc2778a5903ae049c5688a85095d049e00781bb024e0d4a021c04311c613cc2778a5903ae0bc42578ad1089e1dea178c4f3150a010c27984ef14b20bc44254043863e13cc2778a59023a047c3b7808d23fe269475f8dbf1d6a0ebc0218eba863f13cc277811f023a1dbc04691ff054e0edc85e431389de0a9a178c21b207108e604182f884630f2c2324225846208e40ed402d805a0892177c02d24890b6e016919a818700b40614177805a05da16cc02d0c590b46016865e856b00b438d429f807200d4711426186262d344c6843b165d06be264899b063d045e26685eb0bd2045a033c31700aa0982019c30b010500b6235802d035e0a7c5f08033209e44ac6038bb523b619b437883a10db500ce016829f17c2302c0d7803308d60e0c16c8bff075230041688bf905622fd415a8067180e09a45da42d9805a0a7c5f0846b08a60cea14fc02d181606bc235829f17fe158c16c8383075e1ab460086dd0bb61cec32c8be5180d0b6661a81ae80cf1154228814300ce0bba14fc30f035f11ac0d7829f160217bc14fc753053d0b4617983488543216c49d429f805a2fc20d7c02d08d62fc40d783a717c106be0168039181611ac0d78bb5008e24ea0d7c02d08d600e41ce8581180e06bc5ff8c0b094a2d145f685af053e1aa435786b50e5e) (ReplayFast.packedGroup 6 0x132c0ae40a581063fec4728c45095d016e02d8be503ae08cc25782330996277c7aa82b30ea5016e052812700b603e409d83bb04662f9408b8001099609b44ef82b30546158c3dc85a709ea126c3a982b30356199436e821b23563c02151c7531e9d09b611981d7095d049e0dd808c822f30946ec4113895a06ac335872f0b06467c2b1821b1e0d02960eb82330996353c01589a50962238c255815d1d820ebc75c85a7095a3aec0d691a3024d028e050818280d7110c08b4065891a121c0ae404fa0f20642003c0070aa6154400082c90962404400982a300362d9c4ab87dd0b2a028a003c0650582001c30d84b1059246843e78493014a01ac02781a5196a1f44136404f8962404416482c1000e186c27587cf09260294035801106ae130c2e087dd009e278418e81d0814b12c408984d680d70b242414065859212c41608007145a2562003c2c109624044009835b06a60074003875d145a02943bf82e50546458c606400786b60d4c186801d017a0b042d382c909620a8c1c19011004a00448d082a709d6076c6768cb500ca01ac24b8af7050646b44b283f103a2088400382bb1d760abc71642bb81060aec1578b79050a3d8a15dc5391cd6220c6d942af828a094c348866b035101961ad91a119da0d4c2d382a3070640440098011054e10741d482bb058e02944f085610b2627048988065065a038c3e282af0346101a157d0bb0a2e2602032c025155a02a40328fb5055e368a160c2c1059312c480880130592057452c848d098a0b3c52381ea859f12c4164815d0aa6064400084c714b24044009821716ce2f5412f42c98962404400982c90296154412e88d0859317d45b380990702291a160c4b123422852157c03505e10a468fd870a84cf370c1348dcd04ce374409582191b49099e1348dcd0976099c6d2812b1ba1099e6de91cb1ba2372c2d583990b3d08ae1d087ba816702cc1158acb06662152115c22b10ce21b443a8807132e0b2c181840084570ccc4c28b230e1a2caa107c20f0aba10ac2148b1c841f2c542138b46839f46842428bba831b0a441f6415d89f2000427a415383960632085cb851f8e0e247e940b19a76076a04ac67101ce31f48a740799fb238340188fd720ae1514334867f00f22adc070840317ae0dfc0f6815280f338340188fd720ae199c31285591fb212a47eb89f102ba11dc75181d310ed015e31d864902be0c2c04a401b800201441408099003617ac30e84cb00f2015c3bd40798a3a29fa02bc00100a20a04568800100a20a04803801b03ea154c39e8af7225e117a00dc00100a2003c00d80b900ae0a0200dc00103ca02642e7801b00f216a4058844f05c621fc40c40b1800221fc53f877b17f6134c1d587c68037087c0008531016202ec11f801b14be0a0205dc00100ed02c600080770502000404c85310b52083c328864c81330abc19784e709da003c298814b0f0e2f6c0588a5500021864286877706a208ac12c821d02160bb41d9844f202210742368aef0d06026405d4183829e05dc34b826682170cbc27384ed0a62052c3c38bdb14aa18641a8857481630cbc27686190a62003c1578bdb0296139c00082c10a1a1ddc11585b90f0e11740588a55043a060c08581cf0022104c15582e9034e11b426d410b80a2042a0c1c2af065e14c42dc84e700020b040a5850d043a0144276861917b61ddc115878708ba02c42d382c914be042e0fc818302161a3c82780408593004415582e90ebe1c62160c259055d0ade2cc8aae855f269c197413787a60f3c09b91d0809310142068049079d09e61d4912a83630194118827903620ac415741b1846244ac1d491a1093600d40d886650cda19a416486b50c761ca46ef8f771b4e3d82157d1a122560ea424d8269006a06c433382c90c4a3d645178f7480673ae46ef8f7700663dca149c545001909e68d08485225609a401e83b304f2036c06c805100de1114083871716ae23a4040428fa53e07940e8427984d209d601e842480cb3e0c0328ec10fb2020a126d1b10cda002c3d94065846201947c18de71f02128c01a90c30cca19b433486b50c761ca413a8da7049909d67c084bb006a17c4889854511b90196118904f07523de47c182691afa379c7608083045e0194126cf6905623d72118ce53095238841268e4504ea34dc1188da884eb394c1268e4504d209e46d4424d9ca6093413a42799ca202a413a82f706120c0c1858e491c8a392c72783a5056239341438e4684eb020c710424d861236a2118c0c5045e4a0c7248e470562020c1818e4a845b024404142158a2e020a0f9c8b70105073606384a9207a1d8433680090ba9072e46d824f049906361e28aa482f700042ac4165962a138c4c141518b8e207209cc49f00d104ae2d580350e16444c335847f0e5e31ca093c38f08cd040e062883a812f031404b40bb82b204ac13781030176253a00ec127022601b40078ced027214cc18c853b023e13ec22c85a7051e07ac00e82150f6208740e688490e3104fe45a82491389049e08a87a3027214cc08a812700da11e47df84c5027e4a040e8413f80da33b44ae878d253d04e608a8352824f04543d1800f09f613145c487b0822701b40078112823f11e40ed4115834a0d342f685f900da003c4488ba124e611e42e04113a53a234423c87b081ab16640e5404f8be6)))) (q (q (q (ReplayFast.packedGroup 6 0xabe4a7843d13e90a9e10e83b2854740d486d41578c12055c329429d887a449c882429b81320232147c5b513e50a2e036835a84ef00042b3403980720d22131c0831805090e1e484368483186c14d417d9c3200a4182409d88624aa204dc665013a026c31040b386b6011a039c24300e6020c0238007023501ce1968263001e01cc041811b04821874599847502fa0cb4258904f164a23fc22188fb0165098e03982430aaa046a121c001023509060398bfa823701cc04188dd1635038e3ee812d0b2630f2039c0830b86001c134901317ca413c00880e30e46186c4ec811b0752110c4c1817d185e17043d891ad0652090409388f912561fc4491892100e62472120c00713fa0ce2071c5c317ca09a400380e30c3209040418127124a23e44579094848314543b940e38f2e038a0f8c5170b0d07868958eca82c7081c10281ed0279056e1cf8230824b027c0cf8615144203cc34d84d90cea07c40f041219366093c45540a58122211202dd1991aa100ee10e821b0076016c0ed802d007e02940dd8121150a2692090c03b00b6076c05281e70376078c278877f005a00fc0098011021a1e448c2819d134a260405c8261154e1fdc4bc40a58076016c0f181db0996004c00881d1207202942cc91850f221f0a052c03b00b6078c00980a480b700440098791005a00fc08689a5117227a44a789f513a2016c40282a681732a7c475824914cd016e01d8ced043612fc43f402d843a00440098791007600fc086802d0436016c04640a580ca07aa02dc0e1065a33b400781ed14ca012c02d80a503c6079c05c844d051d02e60f180b9095e054c2f084c1029e12845cf40b989e21dfc1ea87c2814b02b407080a514be00740fc40a58b86220202dc241102100b601d821d051600b44e4808d0376076a016c28b043a0044009803b002a0294131802d02c6049412180b50b2e10fc0d38359017244ec80381e309e2016c3b581210cc2056a121c03b043a00b401f84ae82c7004401d821d05160294131802d00261e4401f8277053a090c0b185c51ae50a7605a843f172626345c5843b110909de145802d021a21144038855064a21c2121cd7d1eba090c9414163874621a2016c0110516004c0ac8791021a0a74151802d04022a4c0b1824912e20a9c54d416391560a9c4a4402d84ee056441c82af0fd21ff43f18801087600b42a08162855f0564124880310820a9e21d8aa6854700440098791043a0a2c05286cf11ee0f9c1ee8ad3087e2b3a14eca9f0efa08043f5413f827e273a052c28b0022004c3c8810d02b2029406b85e10f5a0a741008a7308762a9c0a940a58076087401f80a4851f046443e84da8517087400880130f2200ec140828b04360a3c52f8ac311010a3e81c82b707b50a2e00081e284e3143c0f9426d896609c2131c81303c6076c26581d082f31bf473083a11f4d00964a18a35004a46647654025a3321c2c76183f91b81001601c80311bd5000e1368031000600ac6984003805609b4131830d02f20a2c0188d2d187200142d38677004a34a41c480031a46406c8ee828e80070c3418b8d25239634bc69582f30005009661c8025075a0a8c18b91cb095612241be90a3057e2ce2151c4ad1a5a0c34691901b0c461c748e0428f8ac60e241de83648517001c61c40039a6234940018d2a82f309b40bc8c39004a0a92001cd290ac6000a0bcc17904da30e4131802507060eb41d7802b006234a46938d2b08c6404c1454003800a000c1fb83670d860b4a145c031005634c42b180050b4e06341dd83bd1a4634ec0ef89ee82f3098c1368c39061e472c145861b0cee11cc0bc8417005600c41078d2a851700948098c3884db0a2c53a826d0f62098c0219144851729d413687b104c632e48a289cd13810a2630c8a41051509b60368a750b85098e13185c313ee09a47f5426394ea3faa08cc1190105037607d871701b9094e0008262846f2e3c4f2423387d627ca0b6c083008d04e6254853c82230a24385404380aa010a023ceeb008e04440238e29006a04e475b8145095a16bc0b68ee30e1619ac3488253044202fa09cc0471c521c2c33686490272355c34080ef046504e625680471c5200d41d082691dce16ac11b413182860e8409c4047808e04c477384a31dd616ac10d8ea9233e1d0c337888c826315fc0988ee307123baa098c03f07064aba023c0471dc604c41c3838504da3b12098c0471dc6087475b8eeb0ac612b42d781310b06355c3a082690d623414762426da39a3b92098c4ad0b5e4694098404784da3b9477480471d6e3bac1cc85af0bb611ec3a086b105460a3c76242a38072129a023c26d1dd60a3c5a28d5700563b947748399008e3b12147c3ad11c5011e0238d0484db0eac13688e31d8909b67758295073a18048cc413b827638a211bd0570cd61cbc8cf8233842e3aa2105c4c902b904ee76285fb1dcd049e4f188d4822721cc5a7820115ad00f65ef890a806700f402981b100a2472c0eb85c32342121424d82a5061e0e0c019909f017a036c06c80fb0e2e049c83f85e913fe2d5c57b8221010208dc09d8f7f02263e0a09dc1ab0cca039c3e6820b050a3c0a093c28f0ede26ea08bc127126607f447e4109802a404c27e8109046203a408b8646824f012c3fa41178462050c3a98d7282130e0c00a89c304620e4c084821e81f3) (ReplayFast.packedGroup 6 0x2f02016c149012a03dc2558fcc800b00b4023800513e23e5403882151045001603a802d000a02145308099089e20ba01bc03b144d00b6002802d1e9a07540428075099244ec02c81f9058a3a7402a8d81008a07b4023906920de199433881b5044219ac3978f971f2a1e045d78f110b6e3e4401b81031bd500de0a18e5907561c1a016c075000a091c01b8085017e07948108075000a01546c08247016a01bc83786650dba0eec7cb802d175203a403b80fd01fe3c447c7856501ea0da203bc247016a02140f28075005a2ea4074800500aa39640a0829d0c8d00b603a8005010a02fc0f38f9703ca408412380b500aa0004023802d1cb20504172907d1f1e2f8c0588076817f01d41238ad1016b01d4002808503b601561fe8ccc800b156402389cb01923e4c002804703e627c46f581ed07f619a433f8205018a36040e98972800b032403a8f931bd602d44f881ed00e2011c7a68843000a078c1fd820300aa19b433486490cfe08147ca87a1228a04e472c80bf01223e5c8178f8e8193011c8ff81f280eb01d4042c08d008d01d68ac81d7008d01c60708005008e01b47c990570cd219fc05e8f9503e609c4044851f17ad01be2548f9480970ccc89140238106008c3af813500fa0602011c0230106091c10b91ff15ee1484576850f06c207b4025806f04ba06fc0ea826d07b501be4a989db1406274c40d8195029e0932011c0830a0e2af4335872f004601bc62f82170c1a454414640238106141c22d875300c6008a037c06f168a00345cb406f968a1042011c2170c19007e028806f00e2036406d801f020a022457680dd0532087a00fc06d00a201c40119011003e09e48e58075010a44ac1c1849b083a218406480a9035619a433f81011cfe3a246db85630b561ee2080c00f017a00342a281790b56164456289b3154e2eb2064c06d00a201c40119011003e09e48e58075010a44ac24d8485083a218403780d901b6003c080800d0a8a0aec1a68443236e041c2da85ab036206ac14c8667019218946454107958a2e8c0aa8b808203122424d804d035619ac33385d30e5e18947ee8c730b5614648e085231f5e40ac0e7408589360b5c0428eff1df604047784085801a02146e88dc9020316ac088408585ee06ac77085d31db101d6011806d02362dbc123805100e2404400f91cb01060b5c4c1912b090a09e420e886100de2fec22191b700ea2b2458e848b15922c7458a89090456138a011c06d00a2218403880d901b6008c0418085128647c446140858706133c424402380a201b443080db01b201c4037801f0046079404683b68047008c19b844d08960d341148afb054d007e028806f00e2036406d801f004603740808107043e0ecc2af8299054a2c445768226803f01b40288861017a0224042801f031623740e389b520fe17a420c820e83170794046401f83ca021404480bd003e41fc2f48419011a083c0e3401f81b62dbc0c58051043a0a640f28081011201b4430800f017a0d4c15e801f038e125c130836b03fd007e26d801f22560a0c4ef83b2854f008c0838337152907fe153877a83f707ec50d81ff03f62a8a15cc98f100e08044bc42a389462d7c3e4429d8ae63e5c1d08e58839307cc0234127808e049c0e4420b8416246a145caf3024e0c0c5cd42778b162442079c94901e62362049c14304610026004809284e7149436390de828336040a08e58849b024414e407780ee08ec7cb8e591b020e8413941bf837e44ea11dc5730ea5082e47b813311d505d60ba833882ff1f9400788b081cb12c410540b180d6413c09a8723162213ec1a781d502fd00de01b80b0812b088c04a868c81c712a40a1824d1049010e03b806d04d2039411d806d19721a1489d8b67166e2d140f589c100ca010c30d914501c508ee036868504d2039489d8cb925410096424802481cb0d5c07281d7953a020a072c3570476011a03bc277051609a403b81d7116e039454e4293a27607aa13bc06d0ee6020c1458046838b22e446f89e4824b0a8c61b40198d46049432091368023004400c81c50ef108ee54e8338840f223465f91911cbd07ee7fc8a2503f6213a076c00101da02641038a611159081e076809900ca00048ac90210112155410e883481db085c00080ed02a2081c30c9026840f2ff412f41518002234c13b40ed801e00040458047010605441038247000203b415781a2840f0004602825e836f0e0c95782fa82f3020c149820680f301e402340c9897a12ec750404d9dfe0134134804d00da3e9c3a9876902f220ac1cb828d19723f945f184930e61013670e8fe707f619a433f804d017a03247ec8a5702c50326026805100de38747f383fb0cce18943368649058200c40648f831efe170c22291c11f6a08ec26a80831f8a46dc14682f50ef63f941d783a9015217647ef40c980a238747f383fb0cca19c40e98ea501923ed41af81b68193013402881d301b201bc5c6808c809b38740268fd90ab2295c0648870809b38747f383fb0cda1ac402684bd09763a947da823b1f8a0f040b48fa6809b38747f383fb0cce189416080312226137c7bf853f1c3a00c488983fb0cda1ac433286710c460a64752804d1f6a1b440b481791a0a3e9a026c04d036e0ae40f683e303910b062548852857f2d3c1278ad48577003c84842b780523862159c43d0a91)) (q (ReplayFast.packedGroup 6 0x2aca024c8f7122e08043f740458086076a01bc0bb008500b601b8011008a000c0028a0f002a09a489591a10706126c01683a9035a19ac333872f0c4a01240388fcf16c639d47e9805f18e501c61858e091c1a16ac1d840498022000c002912b005a0ea414b8e0b1cf23f440af807116c900b600880052342126c895838304d2000c50781ad009239dc0548e730b56158c01640498cce1894335872f002201247e58fc91f9a16ac2c1805f88f6145c26e40498022174c03c4045802a00dc0368011052a1bac0088045008e0a5405e8119197e01f4334867f0ea6058c2a2882a808b004414a88b6806f00440b6401d802222dc00e8037008a007e04580af003e4072022c011116e011458989d9143d011600888b724ca2b2402280ab030e276485e801113b20a5c1e88b1d06ba20342218164808b004444a40378022072200fcce717f500760088514802b0384008c045033a007402f832d0162004401b801500910076008805f003a08cc463401d806e0044058805f003e0cb423c81e309b20de40428a6312960614156801c810b007c23c81e309b200dc0088045033a017c196800f07d603cc0c2824b003901260428049158e0fac47a4085846622d2024c04912ee166c21a8153212a0614945404987d6227c2cd8435039642540c281fd11910046008803795b202c454f8045033a017c19680158b9a02742c78982802302c402f801f065a0214053859b086a091c84a81fd0b1e004405f81db002a23241248a1080230cb402f8085014e10d484a858f016207f42cd82470092007c4db813f0b320044676889903ca00da053c085008a067402f80b1065a02d44a685cd014d02d6058805f003e0cb412e8a4d03b6136400a837912bd0216058805f003e0cb4042895b04ba29340ed84d9002a0de44b340858162017c00f832d016a091c0648a4d017e076c26c8379002a021446c40c9816a017c0588613008a0cb442c89d5029e231c0a28bcb07c240ac1218196816b017c19681a3086610bc4fc804904ba08e2058c05f065a003c4f880d9016202fc06480b516a10326007898e816b003c2cd858f0ef902c6196800f016a0484058858f001e23c41f58ac4816b0cb405a81a307d6032206cc05f001e0cb4585897f0b1e2a8a064c045136902d600788ab1292166c482405f80be01144f7405f816a01140ce801f065a003c06e8945160e032452e88510a4e017c06c8bab03c6093c2a740c9803e032206ec0b5003e037406f80c98192047c00ac1bd0029037e02288a912fa067400f832d001e25844d7852701be26c452680bf09b225bc124837481bf0114454832d049e153428b898281bb02d402f80c901b247fc022819d0092294421086070a2e10f41db85051445036e0f8808281b3007c23c40c9808a007c0c284c108f2007600f81db037a078c0c2804503ca00743bd80c90f22042202fc01f04ba076c00a805f037a293400e8045001e47fc1414015817e007c526801d04ba076c27584f103a202b43b5859301920054109821f023a130c33e40c98092007c2d9803b008102fe00f825d03b6293427880490b3207046768899038607a401b40b5801e01145a440b1801e2eb41f58948814f02744c140959b3e34b41428d8c806f14dc01b8040810b092450c407b87360e6405440779236228c47b859b122901d677f8efb025638c2038c98b04c10126024801f08f2091c022832d17d5012600f800703c6011441780070b85011602489e5065a0114038808d009228ec1a68b0f0a522b240078b19003e078c26c8733130501260248075003e0d34038808d00ee019430286b7076d01d6024804500e20d3400f81e300e901de022801f000e078c0248071069a01d643f808d001e27c44eb89e71172066c18d89f48093169c038808d008a0d3400f86050156090402489071a9e3acc003879a80930d3400f8605015633b430d8071011a011429083b7000e16fc0f1852a808b007c23c804500ea012400383448093011403a834500e2023402280750b2e0694514834d003e0cb400784d9022a11640a5813713ca01242888a6b11be23dc4868917119a244c30a80a7059609ca03ac1a5008a28a420e861b00e20d34196800f00ea053403d850913ca01dc04a851715b2246c0cd808513250256038832d001e10e2042c42d0a2e2cac52483bf168d01ee0228075029a01c41a6800f145a001c16f808d046901de593898f168629142d88b5080eb091c1a6800f071a0f945888b31121e2c7c566819b06362cd2022c21d008901c60d2801f1121011600f80de807f1274811847080070014001803f0b4e08740378876807f00fc61a83af075a01c4029909f052e086c4da804480e3087402a806f896203e202cc4b102b900fe01f821d2026170a022c0451fa501560f189f2805b127c8d2888c80070014001821d0059011608582e6805b170c43b81dd13e5000e10e821b04d212c4016804501ca169c47184ab070606bc00184ad058606b2022c0451aea352c6b38d851a4e088c01881b90ce640b2022c045005612b40d6866d0c6a015474d8bc11d3d015625681ad0cd61a44397866d0c6a1994311805502922f046448f1c80ab12b47828f57233e44643a540458b5e3a6c6ba8f57005640b425686650e96188c689402d84d212c47b88d951d4601ec0158223005a169c0728fab0a02) (ReplayFast.packedGroup 6 0x5414440d5802a0562067c01506fd032600a8192818f005419c40c3802a05a205fc015166d02f600a87728177005422340b9802a14b205ac015197102ce00a81a68163005442740af802a2152056c01510e902ae00a87ee814f005443340a5802a217a051c01510f1027e00a880e811f005444b4077802a0d5a008c011228901ae000801e801300ac06380090a05012e30c8c772106430406a402d802e353a007c00f0002275a007c001011e27bc0168159001e091c000801700be0d2c03589e5009618fc3508c8700ed012e025894e80d700b40078865100e187400b8875087a01ac12c886d0fde21cc1f48869099a027a03bc25900ed003e000808f001e27ba025c0170096279a007c05f0696003c00085a718121e0a03bc00113e5003e00089f3155e00042cc887f0b46005c02f802d14fe0d2c4f9800f02b207dc64386a30c82028403b82b3140102863f7809f87c621aa047c01708c200040474077802e2c84589804b1311003e4fa8001801e027c43a80011326024458e400190c62d4c03b8021002e003c43a819f190e1a8c320817b065a00048c486cd1876292431583431235027e00091890d9a02843158a41013e01dc30588630042003c00b827b0d3619d4403895f03de2612050c09f10c61ffa04fc07702f60cb44318021001e005c61b859b0d46027c43782b3162d027e00b8077186e1a6c349817b065a00048c486cd001e18ac04f9103014a2aa204fc60b013e219463c8a3a813f005c61b86a30c1610f415987e7108901de4bc800f10aa2b240488ad9087a000400b817b0d9a46241968157153e2b4c0a78a410c5601dc32a409d865a156204dc0171d7d02063b980b280d706544cb812505ee364200fcb51122e2b5400b898f003e066c305827f0d4600b443882b31631007e0cd860b002e09fc3518657131e0cb400f83c701022cc40358b4907d610d463f8b4f07c2059c0b88b3b028a050c2bc80cf249a21c2040c43b241d01ae00b801f078e0cb4035844316761c8c1f18b4e803f0cb44c78b190122007c43840719d223a4c2ed8e8e80db3bec77e85db1de9007e00880e0802b004400a401d8416228a008c0170022007404d8210803b01c4028801f03a62bb400e401f802200b4036809b003e46842438011249a069483a808103d5026e028807103a62bb2038c02d002e01b4038809b05d6046a04dc011005a005c036800f0136084429092650b8600f43fd409b80e201b408d4071802e00b404d80110c0201b4016801709ca1da47648dc10b5a01c42bd866908fa1ca428d8eca81373ac44808768811f27bc4eb85f72129022e045835300bd02368c48c770041021626c82470b6a31dc4f9404b8122012a00cc19f013e006413f4021810a09140428a7f001e22cc01e8a8510fe00845198001048e29045f7852923b206cc0f18061064d00860008020810b42f443f8001011a29041b88a85048e210c519800f010a22cc01e8c79001e021445980911146093c4c8408d950a091c6044085950a091c604887f000229048e2403d80fa24bc43f832d007a093c042817b0c850216007879e807b01f401e807d10fe0cb40bd834080fb01f4127832d10fe02140bd8916810b01f4042824f0fde0cfc85e4085849e246c475824f001e245c542887f030a28cc2938611048e005c3aa88a304fe04cc34d820905b640e413b407d802e24645a9819b00fa21cc0078b4f217a145c55985cd220210f44c8407d923221fc85e832d067e0ccc15f8b29000228e203cc0bd02e901de04f80a1147901c665f81a9111a00c46f8405f802e011a024c8d119cd01162568110802f005c008808d008a012414c80e08093005c04680450366003c0168011009214540d08979131e228c8f787f31ffd012600b808d015a00440078515034241d444a91ef031e012485d80b913022d746144049802e00440078407216e128448b8ab115aa2a0c13e814f0252023a022c0ad002244ec44a808b0059005e0248045002e017c0468099043a14c45ed825f042e1c7c2588078808b01c403b8017011a012404c82470ab2011419691c50b361ffa038c049002e017c04680710a6218742ce844f2092001c290821d038901e6011804880e3005c02f80508093005c02f804900e220ba03bc01700be27ba038c29b002d012604680170c3a006c8604045802e017c4fa4017802e2b6415c8017008a29bc024812910aa066454f826f00e217340c180c101b5011604689c90376008412b804480e32b5400bc01704022d443058071033e0ae403b8247256e09f203bc017040209ac09e89c9033e01c45a885cd057201dc03e8a8300f2053c30587bd009242ec094827d1ba6030c35180ef2322043c04d817680fb06ec5b5823d164e048c0514079845a005e4228875057201e400b8083087a107a00bc5cd057201244388615139209ac2a085470b1e21bc88186930d2a1a6c15a80170b1248ec08940798336012203bc209029e099434b86570f26020a038ca9f04022ac202fc08d0002008402f824704ba1564129832d011a020c1a9913b036647140388b4b1502183c48a407180e20fac3d58b5280e31eac48d405f811a14c4000859d02f600040468021065a0a6c02f84c102a6239c2c785e080bf0234010832d03ba06cc03b840700be2a1c56c860f16a5017e02f858f0bfe264202fc8eb07d6))) (q (q (ReplayFast.packedGroup 6 0x1e42218262803b087c1048017003901465f2821f041209a400b87cb003900ce28b807e802712c413480130131006e0a48092802709a45f28feb00ca039402b84b1002e01fc019806f00260e0c02882a90036028400380e30199004e258806900ca016415583db00262c145ed81ea80a300cc1c183a900e201440ec80e30a6a211a037c01f15ae264405d8ab280af022403780571a7610fc00a4057800e022403787b117ca087c13484b10102030c02b8225014a461404240c3811201bc3d884cb00be0bf403c40bd801a241a057c33f015d02ee2e68940817300341db4073800a272c764854b00e500d62ed8035052212042b7407f923601fc05c8b4d031226044fa8599247501fe4c980ad003e2b6434586a30c82195c30a8199002e2c74048807f01a2034c0a1817102c102e6230801480db005c004402f80da00ba000c00101d1007e000801e8093000402440b78002037a058c00101b9029600080da813f000411b409d8002045a04cc0011429023e000875c80f3000403c408d80024a42045c00102dd02260008250810f00045754085800202f2040c0010f7d01fe00080ba80ef000451640758002035a034c0012479019e00084f680ab0004058404b800223c2022c0010149010e000809e808300040474031800201da013c00116e5003600480410086009c0068b5b1ba200c468d827900ce01146e440319ba204c48e58da4804f0104006849d06060bdc0238031004e476c332866d0cd6199c31186350e5e1894166804b074a0ac47678ed50b56158c1c484770a2e1962025cee10262472c713402780620c0c02382f700820034025802704f20e946aa404b8606011c17b80430082012c02a848f00ce35541588d5280cf46848e582d680ab358476a80671dc1012e0008041008600341438d61225646848e5801f07060b5c06380f0804f3bcc76c85ab0562465c767400d8086373486186650dba0104013800d074a3bbc02a8efd091e0e24717837b04323ab2021c0010082010c8e68007008e0c0c68d8da50422050c1d28dc9071612a40348dd080830104003804706060bfc6e540418082372c17f804705e637141588dc302fa01541338d1b16b60f32020c3030616011c54b8ef5056201040958e2d009616ac1d6912b16b100be0178dcd1dfa0154004812f218601d4335872f082a3bbc1d282191dea16dc756402f8012373477e8e2f06e6123c38583a100ea3bbc336802f074a3bd203ac00d137e3b7202ac0e10b86237402a40738a860022028cd610bb6356a025c00906160c0c54b8eed1dea011c15882871da101066e8830b1df1006e6a98d331a9235841158d58802b0004079400b95be2f5a004c0091abe006c765800b01863b4a005c0010012357c00d8ecb04d23bec77f85ab006612ec0208383075a3bc42b1800b08c20052005c3bd031a0fb40058cff0dd101060048d5f03c2006e6128efe8013373c025804109a200ac77d801b1dfe16ac8ed83cd0e22444c332866d1da63a4423e86b50c76002402382b11dbe2b4403f82d48097006c77f80411df6373c0258ef705ea0c0476f804705623b4c2d583cc809700cc8e5801a8083006c5f28033810200b677f80211abe38c401681311df500b671880211abe050c05580211abe001c19040219c6201d41348b411d95006e77f82a11d95003e01183b68003006c8c480210c3a16f400d8559065a00b4000800e8043008400d802d0002022c06c825f042e1e72010c01b0ab20cb401680010132003e007825e803700cc00d8041000e0082020c0330036012a016c02d006700044f2402d803600cc00b802c806700cc26c8ac300020a3c019c0410066006c000853f0096001c00682b71df60314067404b802e0eda020c0330036014422d80072312006c028803308b6001c8ad8001010900ce00d8001006622dc4f240338036000404380b70116187423780510066017c03991cb01721eba010c0170421006e01080410a42000400d804b02a2022484b408780a20a02025c05100820a02010c04100a2005c0468021013a0104290800100a2023414080870042012c00b8a41162e2c6c1ef8306813b0104483408d8a4200040208a4100e605fc157808d16fd0226196800e810f148418b8558808314842978041010e18642ab408780820274290805f062e0104520800111590106076800700a2021c10e8040810f2bdc04480010a4203dc59282dd182e087429080ed0696001c07b8065010e251c09a8b1100460f62043c0b3010d022607680f7000e154c2908317069614bc096808915ee2d9c205840f17b60f5c32e40f7813247fa076c521089e03b205cc05f000202e414583331175008614080010096008204dc15b00050146000805080671864000904900960c5484b402d9d7e36fc17b8eb48007000c00b8eb0800700b404d8033000600b4028802d013601ac13485430a8e3af2001c00304d221dc1348f6d046200d482b86670c4a12748e080c31ead03d613480e0806700b401982690889031e04885170159015e12d8376809b01346d1402f805e015a053c1fd02d501e603c801e80b7416c02d403fa3b6444401f407980f2031c19880a681e7005c00a40e992e225fc455860f1365020677f8ecb074e38c200ac0150101028600a80a081c3005413a40df802a07ea06ec0150a25036e00a812681b3) (ReplayFast.packedGroup 5 0x10401588250cd21ca425480011bea37646e08de90b5e052404380b7207609542eb80a6801f0024000801b12150036000800303c5002e0008003000e078a000c06d043a08ec00180010016008c6a8400b8006000401c88250cda1924007800b028602ac00680c51d4e2124031400d9bea42fc6ea400b8002008c7114001843a001c001800b0002367c446866b0e5e0072000c00b000e000c0008d4300ba19ac397866d0c9219940738003000e34b40078d6d01de35745e884a91b4216dc24783a10aca08346cc8d9701d6161464e83a50ad2032404a80c10305000602e86670c4a19a4394866b0e5e12a400580070006077c0d9825704ba091c00c800d0a8a00040098091204646e2006c00f000634cc6a691511ac1002e00580170059002e003800b001a003c7178ead002a3bf2006c083000e091c15b80c5015a145c009400b80161074254802b0352199c312866b0e5e004400685451916051c01f8477096e12e42be83e905de012a006c0070006077c0d9825704ba0034484400b805606a43368649000e003c00580211e823f8c85f8e828043000c0058021005606a4335872f0cda18ec003800f004a39042db80a8804b001c04b8029006a386a010c007005d002e01581a90cd219fc335872f04ba000c0058011070601ec24a80b1004207b46288a5317ad00867168db3045e39aa005c02b035219a433f866b0e5e000c8ff81ed002201ec24a800b17ae04c452940118056038c00880a88017002c716401f8cf646ea00ec00f000601346cf8d4522a235ba00cc00f000634c468c91511a3900561d08062802316ac151400f8436003a004c017003e00cc004400f842e005c00187cb0039000e00180370022014c10e84448007000c02181d3001e005401891a1016a121c1494015801e000c02181d3016a4684243829300f2017a007c003008600dc103866d0d62074c05a801500620c34149850f001e020c0124015802e011c010829f20e201cc00f400381ea005401b80450032000c00b80bd0042239c28b8074800724a40014019802a010c01b8027008a47bc0208019002e47bc01ed1ff017100660418018804f005401b8045004e005c4988017003e04ec03e80ae804f00dc0418ac9007a04ea00cc32d0086022c564890b0006093c01380190145011605f804480070184001809b2331011610f90010c36142c11f403d80c21da401e80028087005c04f8008808301fc00f80170012145c51d4013808601540208ba70089001e00984b100a216ec03f825d00ee019c047804913ae06440278057209e178c60680070e45015e06a85c9003e005c20e8007081244041918517209e)) (q (ReplayFast.packedGroup 2 0x1423681b71621004e0b98dc10f16052404e4011801600ac412866d0c6a003c08691ff002200f451b80cb010e023455380b6802347fc020800f001600ac412866d0c6a199435a80010ed200440e68013002a136a009c3111782004a00bc03300d5005620e810d010e023405b80c9154d004e00f8ec28023) (ReplayFast.packedGroup 1 0x43001a001c00480830002000c02d400180da003c00580010006076c01d8011037a07d40f2876f0f2203fc07d80b3002e00043b48013039a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26263 : (runProg 6 (evenMask 217) (s26263,get4 s26263 0) p26263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88) u118 118)
  have u94 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u118 118)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s26263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4750 u76 76) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1202,(R Z5296 u20 20),Z1202,Z1202⟩,⟨Z2319,(R Z6087 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R Z7013 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R Z4882 u126 126),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1631,(R (R Z5613 u36 36) u100 100),Z1631,Z1631⟩,⟨(R u49 Z2518 49),(R Z6445 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,(R Z7162 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5007 u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1939,(R Z5743 u96 96),Z1939,Z1939⟩,⟨(R u49 Z2701 49),Z6691,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3742,Z7568,Z3742,Z3742⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5146 u78 78) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2135,Z5835,Z2135,Z2135⟩,⟨(R Z2988 u26 26),Z6841,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨(R (R Z4080 u76 76) u96 96),(R Z7686 u122 122),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4782 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5448 u93 93),Z1341,Z1341⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨Z3317,(R Z7083 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1758,(R (R Z5659 u93 93) u96 96),Z1758,Z1758⟩,⟨(R u49 Z2544 49),Z6547,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3617,(R Z7369 u122 122),Z3617,Z3617⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5023 u76 76) u102 102),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z2016,(R (R Z5762 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2779 u22 22),(R Z6721 u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3797,Z7601,Z3797,Z3797⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5163 u78 78) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z2152 44),Z5864,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3062 127),(R Z6882 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4368 u126 126),(R Z7764 u118 118),(R Z4368 u126 126),(R Z4368 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4837 u126 126),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1390,(R (R Z5467 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2370,Z6260,Z2370,Z2370⟩,⟨Z3397,Z7104,Z3397,Z3397⟩⟩,⟨⟨Z356,(R (R Z4933 u20 20) u76 76),Z356,Z356⟩,⟨(R Z1812 u100 100),(R Z5700 u93 93),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2608 49),Z6579,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3661,(R (R Z7511 u88 88) u122 122),Z3661,Z3661⟩⟩,⟨⟨Z579,(R Z5051 u76 76),Z579,Z579⟩,⟨Z2050,(R (R Z5779 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2863,Z6744,Z2863,Z2863⟩,⟨Z3848,Z7627,Z3848,Z3848⟩⟩,⟨⟨Z951,(R Z5218 u20 20),Z951,Z951⟩,⟨(R u44 Z2197 44),Z5982,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6949 u70 70) u88 88),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,⟨(R (R Z4584 u36 36) u100 100),(R Z7815 u118 118),(R (R Z4584 u36 36) u100 100),(R (R Z4584 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R Z4857 u96 96),Z141,Z141⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5507 u126 126),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2454,(R Z6368 u88 88),Z2454,Z2454⟩,⟨Z3465,(R Z7135 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4982 u76 76) u102 102),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1919 u102 102),(R (R Z5722 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6623 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3701,(R (R Z7545 u88 88) u122 122),Z3701,Z3701⟩⟩,⟨⟨(R Z692 u30 30),(R Z5098 u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2104,(R Z5803 u102 102),Z2104,Z2104⟩,⟨Z2912,(R (R Z6805 u88 88) u122 122),Z2912,Z2912⟩,⟨Z3884,Z7661,Z3884,Z3884⟩⟩,⟨⟨(R Z1020 u82 82),(R (R Z5266 u20 20) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u44 Z2249 44),(R Z6031 u70 70),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3236 63),(R Z6978 u70 70),(R u63 Z3236 63),(R u63 Z3236 63)⟩,⟨(R Z4732 u126 126),(R Z7849 u118 118),(R Z4732 u126 126),(R Z4732 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4759 u78 78) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1235,(R Z5303 u20 20),Z1235,Z1235⟩,⟨Z2329,(R Z6092 u70 70),Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7019 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4890,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6458,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3575,(R Z7170 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1943,(R Z5750 u96 96),Z1943,Z1943⟩,⟨(R u113 (R u85 Z2739 85) 113),(R Z6696 u118 118),(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,⟨Z3749,(R Z7576 u118 118),Z3749,Z3749⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z2139 44),Z5843,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3018,(R Z6854 u118 118),Z3018,Z3018⟩,⟨(R Z4095 u76 76),Z7745,(R Z4095 u76 76),(R Z4095 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4803 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1362,(R (R Z5453 u93 93) u126 126),Z1362,Z1362⟩,⟨Z2357,Z6160,Z2357,Z2357⟩,⟨Z3324,(R Z7088 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4917 u76 76) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5663 u36 36) u93 93) u100 100) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6558,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3632,(R Z7494 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5027 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2028,(R (R Z5766 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u63 Z2826 63),(R Z6725 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3813,Z7606,Z3813,Z3813⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5177 u78 78) u126 126),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2167,(R Z5870 u126 126),Z2167,Z2167⟩,⟨Z3080,(R Z6889 u70 70),Z3080,Z3080⟩,⟨(R (R (R Z4515 u36 36) u96 96) u100 100),(R Z7774 u118 118),(R (R (R Z4515 u36 36) u96 96) u100 100),(R (R (R Z4515 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4842 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1400,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1400,Z1400⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6278,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3418,Z7110,Z3418,Z3418⟩⟩,⟨⟨Z369,(R (R Z4954 u76 76) u93 93),Z369,Z369⟩,⟨Z1817,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6594 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3682,(R Z7528 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5055 u76 76) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z2055 u36 36),(R (R Z5783 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2877,(R Z6765 u88 88),Z2877,Z2877⟩,⟨Z3860,Z7643,Z3860,Z3860⟩⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5237 u20 20) u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2230,Z6007,Z2230,Z2230⟩,⟨Z3124,(R (R Z6953 u70 70) u88 88),Z3124,Z3124⟩,⟨Z4636,Z7820,Z4636,Z4636⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4861 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1553,(R (R Z5589 u93 93) u102 102),Z1553,Z1553⟩,⟨Z2478,(R (R Z6394 u88 88) u118 118),Z2478,Z2478⟩,⟨Z3491,(R Z7144 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z406,(R (R (R Z4991 u76 76) u93 93) u96 96),Z406,Z406⟩,⟨Z1927,(R Z5729 u96 96),Z1927,Z1927⟩,⟨Z2680,Z6631,Z2680,Z2680⟩,⟨Z3725,(R (R Z7550 u88 88) u118 118),Z3725,Z3725⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5116 u78 78) u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2109,(R Z5807 u102 102),Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6812,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3992,(R Z7666 u122 122),Z3992,Z3992⟩⟩,⟨⟨(R u86 (R u85 Z1059 85) 86),(R (R (R Z5270 u20 20) u36 36) u100 100),(R u86 (R u85 Z1059 85) 86),(R u86 (R u85 Z1059 85) 86)⟩,⟨(R u44 Z2258 44),(R (R Z6046 u70 70) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3248 127),(R Z6993 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4766 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1265 90),(R Z5431 u93 93),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨(R u63 Z3271 63),(R (R Z7026 u70 70) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z262,Z4899,Z262,Z262⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5624 u102 102) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6491 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3585,(R (R Z7318 u88 88) u118 118),Z3585,Z3585⟩⟩,⟨⟨Z472,(R (R (R Z5015 u36 36) u76 76) u100 100),Z472,Z472⟩,⟨Z1990,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1990,Z1990⟩,⟨Z2755,(R Z6703 u118 118),Z2755,Z2755⟩,⟨Z3761,Z7590,Z3761,Z3761⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2144,(R Z5849 u126 126),Z2144,Z2144⟩,⟨Z3042,(R Z6862 u122 122),Z3042,Z3042⟩,⟨(R Z4108 u76 76),Z7750,(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4811,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1371,(R Z5458 u96 96),Z1371,Z1371⟩,⟨Z2362,(R Z6168 u122 122),Z2362,Z2362⟩,⟨Z3352,(R (R Z7093 u88 88) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4922 u20 20) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1785,(R (R (R Z5669 u36 36) u93 93) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2570 113),(R Z6563 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3639,(R Z7502 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z550 79),(R Z5034 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2033,(R (R Z5771 u36 36) u100 100),Z2033,Z2033⟩,⟨(R u127 Z2841 127),(R (R Z6730 u70 70) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3826,Z7612,Z3826,Z3826⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5188 u78 78),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5914,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3088 44),(R Z6894 u70 70),(R u44 Z3088 44),(R u44 Z3088 44)⟩,⟨(R (R (R Z4556 u36 36) u100 100) u102 102),Z7791,(R (R (R Z4556 u36 36) u100 100) u102 102),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4847 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5484,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6290 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,Z7115,Z3452,Z3452⟩⟩,⟨⟨Z376,(R Z4958 u76 76),Z376,Z376⟩,⟨Z1892,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2634 113),(R Z6600 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3689,(R Z7535 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5064 u20 20) u78 78) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2076,(R (R (R Z5787 u36 36) u100 100) u126 126),Z2076,Z2076⟩,⟨Z2891,(R Z6796 u88 88),Z2891,Z2891⟩,⟨Z3873,Z7648,Z3873,Z3873⟩⟩,⟨⟨(R Z969 u81 81),(R (R (R (R Z5248 u20 20) u36 36) u93 93) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2237 u108 108),Z6017,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z6958 u70 70) u88 88) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4668,(R Z7828 u118 118),Z4668,Z4668⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4865 u36 36) u100 100),Z179,Z179⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5599 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u108 108),Z6409,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3498,(R Z7151 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4999 u76 76) u93 93),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1931,(R Z5734 u96 96),Z1931,Z1931⟩,⟨Z2688,(R Z6651 u122 122),Z2688,Z2688⟩,⟨Z3730,(R (R Z7555 u88 88) u118 118),Z3730,Z3730⟩⟩,⟨⟨(R u15 Z732 15),(R Z5124 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2115,(R (R Z5813 u102 102) u126 126),Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R Z6817 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R (R Z4011 u36 36) u100 100),(R Z7672 u122 122),(R (R Z4011 u36 36) u100 100),(R (R Z4011 u36 36) u100 100)⟩⟩,⟨⟨Z1154,(R (R (R Z5274 u20 20) u36 36) u100 100),Z1154,Z1154⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6063 u70 70),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3252 127),(R Z6998 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4742 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4775 u20 20) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1317 90),(R Z5442 u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2345,Z6130,Z2345,Z2345⟩,⟨(R u127 Z3295 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z300,(R Z4903 u126 126),Z300,Z300⟩,⟨(R Z1734 u36 36),Z5650,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6538,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3613,(R Z7331 u122 122),Z3613,Z3613⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2006,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2006,Z2006⟩,⟨(R Z2775 u22 22),(R Z6713 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3765,(R Z7595 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5159 u78 78) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2148 44),(R Z5859 u126 126),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3051 127),Z6878,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z4168 u78 78),Z7755,(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4831,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1382,(R (R Z5463 u96 96) u126 126),Z1382,Z1382⟩,⟨Z2366,Z6246,Z2366,Z2366⟩,⟨Z3372,Z7099,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1789 u36 36),(R (R Z5676 u93 93) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6568 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3645,(R Z7506 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z557 79),(R Z5043 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2040,(R (R Z5775 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2850 127),Z6738,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3832,Z7619,Z3832,Z3832⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5211 u20 20) u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5959,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3106,(R (R Z6900 u70 70) u122 122),Z3106,Z3106⟩,⟨(R (R Z4572 u36 36) u100 100),Z7805,(R (R Z4572 u36 36) u100 100),(R (R Z4572 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4852 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1424 90),Z5496,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7130,Z3458,Z3458⟩⟩,⟨⟨Z386,(R (R Z4965 u76 76) u126 126),Z386,Z386⟩,⟨Z1897,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),Z1897,Z1897⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,⟨Z3694,(R Z7540 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5069 u20 20) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2081 u100 100),(R Z5798 u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6800 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3879,Z7654,Z3879,Z3879⟩⟩,⟨⟨Z1016,(R (R (R Z5259 u20 20) u96 96) u102 102),Z1016,Z1016⟩,⟨(R u44 Z2243 44),(R Z6023 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3188,(R Z6972 u70 70),Z3188,Z3188⟩,⟨Z4696,(R (R Z7832 u118 118) u122 122),Z4696,Z4696⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4874 u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1627 u30 30),(R (R Z5607 u96 96) u126 126),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3540,(R Z7156 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1935,(R Z5739 u96 96),Z1935,Z1935⟩,⟨(R Z2697 u100 100),Z6663,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3737,(R (R Z7563 u88 88) u122 122),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2130,Z5817,Z2130,Z2130⟩,⟨Z2966,Z6825,Z2966,Z2966⟩,⟨Z4044,(R Z7677 u122 122),Z4044,Z4044⟩⟩,⟨⟨(R Z1180 u88 88),(R (R (R Z5284 u20 20) u102 102) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,(R Z6071 u70 70),Z2303,Z2303⟩,⟨(R u127 Z3257 127),(R Z7006 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4755 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5297 u20 20) u126 126),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2326,(R Z6088 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3263 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1659,(R (R Z5614 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6446 u122 122),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3559,Z7167,Z3559,Z3559⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5008 u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1940,(R Z5745 u96 96),Z1940,Z1940⟩,⟨(R u49 Z2705 49),Z6692,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3745,Z7570,Z3745,Z3745⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5148 u36 36) u78 78) u100 100) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨(R Z2989 u26 26),(R Z6846 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7687 u118 118) u122 122),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4783 u20 20) u126 126),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1343,(R Z5450 u93 93),Z1343,Z1343⟩,⟨Z2352,Z6155,Z2352,Z2352⟩,⟨Z3318,(R Z7085 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5660 u93 93) u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6548,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3618,(R Z7382 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z512,(R (R Z5024 u76 76) u102 102),Z512,Z512⟩,⟨Z2024,(R (R Z5763 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2806,(R Z6722 u70 70),Z2806,Z2806⟩,⟨Z3799,Z7602,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5164 u78 78) u102 102) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2153,Z5866,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z6883 u118 118) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4428 u96 96),(R Z7765 u122 122),(R Z4428 u96 96),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4838 u93 93) u96 96),Z88,Z88⟩,⟨Z1392,(R (R Z5469 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2375,Z6262,Z2375,Z2375⟩,⟨Z3399,(R Z7106 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z359,(R (R Z4934 u20 20) u76 76),Z359,Z359⟩,⟨(R Z1813 u100 100),(R Z5703 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2610 49),Z6580,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,(R Z7523 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u44 Z580 44),(R Z5052 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z2051 u36 36),(R (R Z5780 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2871,Z6745,Z2871,Z2871⟩,⟨Z3849,(R Z7629 u122 122),Z3849,Z3849⟩⟩,⟨⟨Z952,(R Z5219 u20 20),Z952,Z952⟩,⟨(R u44 Z2198 44),Z5990,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6950 u70 70) u88 88),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,⟨(R (R (R Z4588 u36 36) u100 100) u126 126),(R Z7816 u122 122),(R (R (R Z4588 u36 36) u100 100) u126 126),(R (R (R Z4588 u36 36) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4858 u96 96) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5508 u126 126),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u44 Z2465 44),(R Z6378 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3467,(R Z7136 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4987 u76 76),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1920 u102 102),(R (R Z5723 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6624 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3703,(R Z7546 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R Z694 u30 30),(R Z5099 u78 78),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2105,(R Z5804 u102 102),Z2105,Z2105⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3885,Z7663,Z3885,Z3885⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5267 u20 20) u96 96) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2252 44),(R Z6032 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3237 63),(R Z6979 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩,⟨(R (R Z4733 u76 76) u78 78),(R Z7850 u122 122),(R (R Z4733 u76 76) u78 78),(R (R Z4733 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4762 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5306 u20 20) u126 126),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2330,(R (R Z6095 u70 70) u118 118),Z2330,Z2330⟩,⟨(R u63 Z3268 63),(R (R Z7020 u70 70) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z249,Z4891,Z249,Z249⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6460,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,(R Z7171 u122 122),Z3578,Z3578⟩⟩,⟨⟨Z455,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z455,Z455⟩,⟨Z1944,(R (R Z5751 u96 96) u126 126),Z1944,Z1944⟩,⟨(R u113 Z2743 113),(R Z6699 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7577 u122 122),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5152 u36 36) u78 78) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z2140 44),Z5845,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3024 63),(R Z6855 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4096 u76 76),(R Z7746 u118 118),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4806,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1364,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1364,Z1364⟩,⟨Z2358,(R Z6163 u118 118),Z2358,Z2358⟩,⟨Z3325,(R Z7089 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4918 u76 76) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1763 u102 102),(R (R (R Z5665 u36 36) u93 93) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),Z6559,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3633,(R Z7495 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2029,(R (R (R Z5767 u36 36) u100 100) u126 126),Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6727 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3814,Z7608,Z3814,Z3814⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z5179 u78 78),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2169,(R Z5871 u126 126),Z2169,Z2169⟩,⟨(R u44 Z3085 44),(R Z6891 u70 70),(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7781 u122 122),(R (R (R Z4516 u36 36) u96 96) u100 100),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4843 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1401,(R Z5475 u102 102),Z1401,Z1401⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6280,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3420,Z7111,Z3420,Z3420⟩⟩,⟨⟨Z370,(R (R Z4955 u76 76) u96 96),Z370,Z370⟩,⟨Z1873,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R Z6595 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3684,(R (R Z7529 u88 88) u118 118),Z3684,Z3684⟩⟩,⟨⟨Z586,(R (R Z5056 u76 76) u126 126),Z586,Z586⟩,⟨Z2064,(R (R Z5784 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2878,Z6772,Z2878,Z2878⟩,⟨Z3861,Z7644,Z3861,Z3861⟩⟩,⟨⟨(R Z965 u81 81),(R Z5245 u20 20),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨(R u63 Z3127 63),(R (R Z6955 u70 70) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4644,(R Z7821 u118 118),Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4862 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5595 u93 93),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2494,(R (R Z6395 u88 88) u118 118),Z2494,Z2494⟩,⟨Z3493,Z7148,Z3493,Z3493⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4992 u36 36) u76 76) u93 93) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1928,(R Z5730 u96 96),Z1928,Z1928⟩,⟨Z2682,Z6639,Z2682,Z2682⟩,⟨Z3726,(R (R Z7551 u88 88) u122 122),Z3726,Z3726⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,(R Z5809 u102 102),Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z6814,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4000,Z7669,Z4000,Z4000⟩⟩,⟨⟨(R (R u85 (R Z1075 u81 81) 85) u93 93),(R (R (R Z5271 u20 20) u36 36) u100 100),(R (R u85 (R Z1075 u81 81) 85) u93 93),(R (R u85 (R Z1075 u81 81) 85) u93 93)⟩,⟨(R u44 Z2261 44),(R Z6054 u70 70),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3249 127),(R Z6994 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4739 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4769 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1271 90),(R Z5434 u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2342,(R Z6114 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R Z7031 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4900 u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5635,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6492 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,(R (R Z7319 u88 88) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z481,(R (R (R Z5016 u36 36) u76 76) u100 100),Z481,Z481⟩,⟨Z2001,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2001,Z2001⟩,⟨Z2756,(R Z6704 u118 118),Z2756,Z2756⟩,⟨Z3762,Z7591,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z6866,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4112 u76 76),Z7751,(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4812 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1375,(R Z5460 u96 96),Z1375,Z1375⟩,⟨Z2363,(R Z6238 u88 88),Z2363,Z2363⟩,⟨Z3355,(R (R Z7094 u88 88) u122 122),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4924 u20 20) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5670 u36 36) u93 93) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6564 u118 118),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3641,(R Z7503 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z551 79),(R Z5039 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2034,(R (R Z5772 u36 36) u100 100),Z2034,Z2034⟩,⟨(R u127 Z2846 127),(R Z6734 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3829,Z7614,Z3829,Z3829⟩⟩,⟨⟨Z917,(R Z5190 u78 78),Z917,Z917⟩,⟨(R (R Z2185 u108 108) u122 122),Z5938,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3089,(R Z6897 u70 70),Z3089,Z3089⟩,⟨(R (R Z4560 u36 36) u100 100),(R Z7795 u122 122),(R (R Z4560 u36 36) u100 100),(R (R Z4560 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4848 u93 93) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5486,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6291 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,(R Z7116 u118 118),Z3454,Z3454⟩⟩,⟨⟨Z377,(R Z4962 u76 76),Z377,Z377⟩,⟨Z1893,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2635 113),Z6603,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,(R (R Z7537 u88 88) u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5066 u20 20) u78 78),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z5788 u36 36) u100 100) u126 126),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2902,(R Z6797 u88 88),Z2902,Z2902⟩,⟨Z3874,(R Z7650 u118 118),Z3874,Z3874⟩⟩,⟨⟨Z1004,(R (R Z5251 u20 20) u93 93),Z1004,Z1004⟩,⟨(R Z2238 u108 108),Z6019,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6959 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4676,(R Z7829 u122 122),Z4676,Z4676⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4866 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5604 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),Z6410,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5000 u76 76) u93 93),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1932,(R Z5735 u96 96),Z1932,Z1932⟩,⟨Z2691,Z6659,Z2691,Z2691⟩,⟨Z3732,(R (R Z7556 u88 88) u122 122),Z3732,Z3732⟩⟩,⟨⟨(R u15 Z734 15),(R Z5125 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2116,(R Z5814 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6819,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4012 u36 36) u100 100),Z7674,(R (R Z4012 u36 36) u100 100),(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨(R Z1155 u21 21),(R (R (R Z5275 u20 20) u36 36) u100 100),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6064 u70 70),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3253 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4777 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5443 u93 93) u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2347,Z6131,Z2347,Z2347⟩,⟨(R u127 Z3296 127),(R (R Z7035 u70 70) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4906 u76 76) u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1735 u36 36),(R Z5651 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2541,Z6539,Z2541,Z2541⟩,⟨Z3614,Z7336,Z3614,Z3614⟩⟩,⟨⟨(R Z485 u26 26),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2007,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2007,Z2007⟩,⟨(R Z2776 u22 22),(R (R Z6717 u70 70) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3767,(R Z7596 u122 122),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5160 u78 78) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2149 44),Z5860,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3056 127),(R Z6879 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4332 u36 36) u100 100),(R Z7757 u118 118),(R (R Z4332 u36 36) u100 100),(R (R Z4332 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1387,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1387,Z1387⟩,⟨Z2367,Z6248,Z2367,Z2367⟩,⟨Z3378,Z7100,Z3378,Z3378⟩⟩,⟨⟨Z349,(R (R Z4929 u20 20) u76 76),Z349,Z349⟩,⟨Z1791,(R (R Z5678 u93 93) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z6571,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3647,(R Z7508 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z562 u76 76),(R Z5044 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2044,(R (R Z5776 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u127 Z2852 127),Z6739,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3842,Z7620,Z3842,Z3842⟩⟩,⟨⟨Z948,(R (R (R Z5212 u20 20) u36 36) u100 100),Z948,Z948⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z3115,(R Z6929 u70 70),Z3115,Z3115⟩,⟨(R (R Z4576 u36 36) u100 100),(R Z7806 u118 118),(R (R Z4576 u36 36) u100 100),(R (R Z4576 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4853 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1429,Z5504,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7131,Z3460,Z3460⟩⟩,⟨⟨Z397,(R (R Z4979 u76 76) u93 93),Z397,Z397⟩,⟨Z1911,(R (R Z5717 u96 96) u102 102),Z1911,Z1911⟩,⟨(R Z2668 u36 36),Z6619,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3696,(R Z7542 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z5072 u20 20) u78 78) u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5800 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6802 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3880,(R Z7658 u118 118),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5261 u20 20) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2245 44),(R Z6026 u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3194,(R Z6974 u70 70),Z3194,Z3194⟩,⟨Z4704,(R Z7839 u122 122),Z4704,Z4704⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4875 u102 102) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1628 u30 30),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2511 49),Z6436,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3542,(R Z7157 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5004 u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1936,(R Z5740 u96 96),Z1936,Z1936⟩,⟨(R Z2698 u100 100),(R Z6666 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3738,(R (R Z7564 u88 88) u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨Z2968,(R Z6827 u118 118),Z2968,Z2968⟩,⟨(R Z4048 u126 126),(R Z7683 u118 118),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩,⟨⟨Z1190,(R Z5292 u20 20),Z1190,Z1190⟩,⟨Z2304,(R Z6072 u70 70),Z2304,Z2304⟩,⟨(R u127 Z3258 127),(R Z7009 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4747 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4757 u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5299 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2327,(R Z6090 u70 70),Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R (R Z7015 u70 70) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4885,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5615 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6447 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3561,(R Z7168 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5009 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1941,(R Z5748 u96 96),Z1941,Z1941⟩,⟨(R u49 Z2706 49),(R Z6694 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3746,Z7571,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z2137 44),Z5840,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2990 u26 26),Z6849,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨(R (R Z4087 u76 76) u102 102),Z7741,(R (R Z4087 u76 76) u102 102),(R (R Z4087 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R Z4801 u93 93),Z35,Z35⟩,⟨Z1345,(R Z5451 u93 93),Z1345,Z1345⟩,⟨Z2354,Z6156,Z2354,Z2354⟩,⟨Z3320,(R Z7086 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5661 u93 93) u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),Z6555,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3619,(R (R Z7397 u118 118) u122 122),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5025 u76 76) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2025,(R (R Z5764 u36 36) u100 100),Z2025,Z2025⟩,⟨(R u63 Z2814 63),(R Z6723 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3800,(R Z7604 u122 122),Z3800,Z3800⟩⟩,⟨⟨(R u79 Z793 79),(R Z5172 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2155,(R Z5868 u126 126),Z2155,Z2155⟩,⟨Z3068,(R (R Z6887 u70 70) u88 88),Z3068,Z3068⟩,⟨(R (R Z4432 u36 36) u100 100),(R Z7766 u118 118),(R (R Z4432 u36 36) u100 100),(R (R Z4432 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4839 u36 36) u93 93) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1393,(R (R Z5470 u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u126 126),Z6270,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3412,Z7108,Z3412,Z3412⟩⟩,⟨⟨Z365,(R (R Z4935 u20 20) u76 76),Z365,Z365⟩,⟨(R Z1814 u100 100),(R Z5705 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2621 113),Z6587,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3670,(R Z7524 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5053 u76 76) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z2052 u36 36),(R (R Z5781 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2872,(R Z6746 u118 118),Z2872,Z2872⟩,⟨Z3854,(R Z7631 u122 122),Z3854,Z3854⟩⟩,⟨⟨Z960,(R (R Z5235 u20 20) u93 93),Z960,Z960⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨(R Z3122 u108 108),(R (R Z6951 u70 70) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨(R Z4596 u102 102),(R (R Z7817 u118 118) u122 122),(R Z4596 u102 102),(R Z4596 u102 102)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1470 u30 30),(R (R Z5587 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2466 44),(R Z6386 u88 88),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3488,Z7142,Z3488,Z3488⟩⟩,⟨⟨(R Z404 u88 88),(R Z4988 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1922 u102 102),(R (R (R Z5724 u96 96) u102 102) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6627 u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3704,(R Z7548 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R Z695 u30 30),(R Z5100 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2107,(R Z5805 u102 102),Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6810,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3886,Z7664,Z3886,Z3886⟩⟩,⟨⟨(R u86 (R u85 Z1052 85) 86),(R (R (R (R Z5268 u20 20) u36 36) u100 100) u102 102),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨(R u44 Z2254 44),(R Z6038 u70 70),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3238 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩,⟨(R (R Z4734 u20 20) u76 76),(R (R Z7851 u118 118) u122 122),(R (R Z4734 u20 20) u76 76),(R (R Z4734 u20 20) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4764 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5309 u20 20) u126 126),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2331,(R (R Z6096 u70 70) u118 118),Z2331,Z2331⟩,⟨(R u63 Z3269 63),(R (R Z7021 u70 70) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z256,Z4892,Z256,Z256⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5622 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6486 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3581,(R (R Z7172 u118 118) u122 122),Z3581,Z3581⟩⟩,⟨⟨Z459,(R (R (R Z5013 u36 36) u76 76) u100 100),Z459,Z459⟩,⟨Z1977,(R (R Z5752 u96 96) u126 126),Z1977,Z1977⟩,⟨(R u113 (R u85 Z2744 85) 113),(R Z6700 u122 122),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3758,Z7588,Z3758,Z3758⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5153 u36 36) u78 78) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2141,Z5847,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6860,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4100 u76 76),(R Z7747 u122 122),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4807,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1366,(R (R Z5455 u96 96) u102 102),Z1366,Z1366⟩,⟨Z2359,(R Z6166 u122 122),Z2359,Z2359⟩,⟨Z3327,(R Z7091 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4919 u76 76) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1765,(R (R (R Z5667 u36 36) u93 93) u100 100),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6560,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3635,(R Z7498 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z529 15),(R Z5032 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2030,(R (R Z5768 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2837 127),(R Z6728 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3817,Z7609,Z3817,Z3817⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5186 u78 78) u126 126),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2171,(R Z5872 u126 126),Z2171,Z2171⟩,⟨Z3086,(R Z6892 u70 70),Z3086,Z3086⟩,⟨(R Z4548 u96 96),Z7784,(R Z4548 u96 96),(R Z4548 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4845 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R Z5478 u102 102),Z1404,Z1404⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6282,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩,⟨⟨Z372,(R (R (R Z4956 u36 36) u76 76) u100 100),Z372,Z372⟩,⟨Z1874,(R (R (R Z5710 u36 36) u96 96) u100 100),Z1874,Z1874⟩,⟨(R u113 Z2632 113),(R Z6598 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3686,(R (R Z7530 u88 88) u122 122),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5061 u20 20) u78 78) u93 93),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2065,(R (R (R Z5785 u36 36) u100 100) u126 126),Z2065,Z2065⟩,⟨Z2883,(R Z6793 u88 88),Z2883,Z2883⟩,⟨Z3866,Z7645,Z3866,Z3866⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5246 u20 20) u126 126),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R (R Z6956 u70 70) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4652,(R Z7822 u122 122),Z4652,Z4652⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4863 u36 36) u100 100),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5596 u93 93),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2495,(R (R Z6398 u88 88) u122 122),Z2495,Z2495⟩,⟨Z3495,Z7149,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1929,(R (R Z5731 u96 96) u126 126),Z1929,Z1929⟩,⟨Z2684,Z6644,Z2684,Z2684⟩,⟨Z3727,(R Z7553 u88 88),Z3727,Z3727⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5118 u78 78) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2112,(R (R Z5810 u102 102) u126 126),Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z6815,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4004 u93 93),Z7670,(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩,⟨⟨Z1129,(R (R (R Z5272 u20 20) u36 36) u100 100),Z1129,Z1129⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6055 u70 70),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3250 127),(R Z6995 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4740 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4773 u20 20) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1287 u81 81) u93 93),Z5439,(R (R Z1287 u81 81) u93 93),(R (R Z1287 u81 81) u93 93)⟩,⟨Z2343,(R Z6115 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4901,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z6534,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3591,Z7322,Z3591,Z3591⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2002,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2002,Z2002⟩,⟨Z2761,(R Z6707 u122 122),Z2761,Z2761⟩,⟨Z3763,Z7593,Z3763,Z3763⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5157 u78 78) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2146,Z5857,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z6868 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4116 u76 76),(R Z7752 u118 118),(R Z4116 u76 76),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4826 u93 93),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1376,(R Z5461 u96 96),Z1376,Z1376⟩,⟨Z2364,Z6242,Z2364,Z2364⟩,⟨Z3357,Z7097,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4925 u20 20) u76 76) u93 93),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1787 u36 36),(R (R Z5674 u93 93) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,(R Z6566 u122 122),Z2594,Z2594⟩,⟨Z3642,(R Z7504 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z555 79),(R Z5040 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2038,(R (R (R Z5773 u36 36) u100 100) u126 126),Z2038,Z2038⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3830,Z7615,Z3830,Z3830⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z5192 u78 78) u126 126),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5955 u70 70),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3091 44),(R Z6898 u70 70),(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨(R (R Z4564 u36 36) u100 100),(R (R Z7796 u118 118) u122 122),(R (R Z4564 u36 36) u100 100),(R (R Z4564 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5487 u126 126),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6292 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3455,(R Z7117 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z378,(R Z4963 u76 76),Z378,Z378⟩,⟨Z1894,(R (R (R Z5714 u36 36) u96 96) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3691,(R (R Z7538 u88 88) u122 122),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5067 u20 20) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5794 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2906 u118 118),(R Z6798 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3875,(R Z7651 u122 122),Z3875,Z3875⟩⟩,⟨⟨Z1005,(R (R (R Z5257 u20 20) u93 93) u126 126),Z1005,Z1005⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z6961 u70 70),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,⟨Z4680,(R Z7830 u118 118),Z4680,Z4680⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4867 u36 36) u100 100) u126 126),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5605 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2505 u108 108),Z6412,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3536,Z7154,Z3536,Z3536⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1933,(R Z5736 u96 96),Z1933,Z1933⟩,⟨(R Z2694 u100 100),Z6660,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3733,(R Z7561 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5129 u78 78) u93 93) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2121,(R (R Z5815 u102 102) u126 126),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6822,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4024,Z7675,Z4024,Z4024⟩⟩,⟨⟨(R u85 Z1167 85),(R (R (R (R Z5276 u20 20) u36 36) u100 100) u126 126),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2295,(R Z6067 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R (R Z7000 u70 70) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4780 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5444 u36 36) u93 93) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2348,Z6139,Z2348,Z2348⟩,⟨(R u127 Z3298 127),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4908 u76 76) u78 78),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1736 u36 36),(R Z5652 u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3615,Z7355,Z3615,Z3615⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5021 u76 76) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z2009,(R (R (R (R Z5760 u36 36) u100 100) u102 102) u126 126),Z2009,Z2009⟩,⟨(R Z2777 u22 22),(R Z6718 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3793,Z7598,Z3793,Z3793⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5161 u78 78) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2150 44),(R Z5861 u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3057 127),(R Z6880 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4356,(R Z7758 u122 122),Z4356,Z4356⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4834,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,(R (R Z5465 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2368,Z6254,Z2368,Z2368⟩,⟨Z3392,Z7101,Z3392,Z3392⟩⟩,⟨⟨Z353,(R (R Z4930 u20 20) u76 76),Z353,Z353⟩,⟨Z1808,(R Z5683 u93 93),Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z6576,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,(R Z7509 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u44 Z569 44),(R Z5045 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z2045,(R (R Z5777 u36 36) u100 100),Z2045,Z2045⟩,⟨Z2855,Z6740,Z2855,Z2855⟩,⟨Z3843,(R Z7621 u118 118),Z3843,Z3843⟩⟩,⟨⟨Z949,(R (R Z5213 u20 20) u102 102),Z949,Z949⟩,⟨(R u44 Z2191 44),Z5968,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6946 u70 70) u88 88),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨(R (R Z4579 u36 36) u100 100),Z7812,(R (R Z4579 u36 36) u100 100),(R (R Z4579 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4855 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1435 90),(R Z5505 u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3462,Z7133,Z3462,Z3462⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4980 u76 76) u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1912,(R (R Z5719 u96 96) u102 102),Z1912,Z1912⟩,⟨(R Z2669 u20 20),Z6620,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3697,(R Z7543 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z676,(R (R Z5091 u78 78) u96 96),Z676,Z676⟩,⟨Z2083,(R (R Z5801 u102 102) u126 126),Z2083,Z2083⟩,⟨(R Z2910 u88 88),(R Z6803 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3881,(R Z7659 u122 122),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5264 u20 20) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2246 44),(R Z6027 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3200 u30 30),(R Z6975 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨Z4716,(R Z7840 u118 118),Z4716,Z4716⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1629 u30 30),(R (R Z5610 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3546,Z7159,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5005 u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1937,(R Z5741 u96 96),Z1937,Z1937⟩,⟨(R Z2699 u100 100),(R Z6667 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3739,(R (R Z7565 u88 88) u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5144 u78 78) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2133,(R Z5827 u126 126),Z2133,Z2133⟩,⟨Z2977,(R Z6828 u122 122),Z2977,Z2977⟩,⟨(R Z4072 u76 76),(R Z7684 u122 122),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩,⟨⟨Z1191,(R Z5294 u20 20),Z1191,Z1191⟩,⟨Z2317,(R Z6075 u70 70),Z2317,Z2317⟩,⟨(R u127 Z3259 127),(R Z7010 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4758 u36 36) u78 78) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5302 u20 20) u126 126),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2328,(R Z6091 u70 70),Z2328,Z2328⟩,⟨(R u63 Z3266 63),(R Z7018 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5616 u36 36) u100 100) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6454,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,(R Z7169 u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5010 u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1942,(R (R Z5749 u96 96) u126 126),Z1942,Z1942⟩,⟨(R u113 Z2738 113),(R Z6695 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3747,Z7572,Z3747,Z3747⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5150 u36 36) u78 78) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z2138 44),Z5841,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2991 u26 26),Z6853,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨(R Z4092 u76 76),Z7744,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4802 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1357,(R Z5452 u93 93),Z1357,Z1357⟩,⟨Z2356,Z6159,Z2356,Z2356⟩,⟨Z3323,(R Z7087 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4914 u76 76) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5662 u93 93) u96 96) u126 126),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),Z6556,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3620,(R Z7491 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5026 u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2027,(R (R Z5765 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u63 Z2815 63),(R Z6724 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3810,Z7605,Z3810,Z3810⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5174 u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2156,Z5869,Z2156,Z2156⟩,⟨Z3071,(R Z6888 u70 70),Z3071,Z3071⟩,⟨Z4464,(R (R Z7768 u118 118) u122 122),Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4841 u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1394,(R (R Z5471 u36 36) u100 100),Z1394,Z1394⟩,⟨(R (R Z2396 u78 78) u102 102),Z6272,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3417,Z7109,Z3417,Z3417⟩⟩,⟨⟨Z366,(R (R (R Z4936 u20 20) u76 76) u126 126),Z366,Z366⟩,⟨(R Z1815 u100 100),(R (R Z5707 u93 93) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2622 113),Z6588,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3680,(R Z7527 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u44 Z583 44),(R Z5054 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z2053 u36 36),(R (R (R Z5782 u36 36) u100 100) u126 126),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2875,(R Z6747 u122 122),Z2875,Z2875⟩,⟨Z3857,(R (R Z7632 u118 118) u122 122),Z3857,Z3857⟩⟩,⟨⟨Z961,(R (R Z5236 u20 20) u96 96),Z961,Z961⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6952 u70 70) u88 88),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,⟨(R Z4600 u102 102),Z7819,(R Z4600 u102 102),(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4860 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R (R Z5588 u36 36) u93 93) u100 100),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R u44 Z2467 44),(R Z6390 u88 88),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3489,(R Z7143 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4990 u76 76) u126 126),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1925,(R Z5728 u96 96),Z1925,Z1925⟩,⟨Z2678,(R Z6628 u122 122),Z2678,Z2678⟩,⟨Z3706,(R Z7549 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5101 u78 78) u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2108,(R (R Z5806 u102 102) u126 126),Z2108,Z2108⟩,⟨(R u49 Z2927 49),Z6811,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨(R Z3976 u76 76),(R Z7665 u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u86 (R u85 Z1053 85) 86),(R (R (R Z5269 u20 20) u36 36) u100 100),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨(R u44 Z2255 44),(R Z6040 u70 70),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3247 63),(R (R Z6981 u70 70) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩,⟨(R Z4736 u76 76),(R (R Z7852 u118 118) u122 122),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4765 u78 78),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u90 Z1264 90),(R (R Z5311 u20 20) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R (R Z6099 u70 70) u122 122),Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z7024 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z258,(R Z4893 u126 126),Z258,Z258⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6487 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3582,(R Z7316 u88 88),Z3582,Z3582⟩⟩,⟨⟨Z470,(R (R (R Z5014 u36 36) u76 76) u100 100),Z470,Z470⟩,⟨Z1989,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1989,Z1989⟩,⟨(R u113 (R u85 Z2745 85) 113),(R Z6702 u118 118),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3759,Z7589,Z3759,Z3759⟩⟩,⟨⟨Z758,(R (R (R Z5154 u36 36) u78 78) u100 100),Z758,Z758⟩,⟨Z2142,Z5848,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R Z6861 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4104 u76 76),Z7748,(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4809,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,(R Z5457 u96 96),Z1369,Z1369⟩,⟨Z2361,(R Z6167 u122 122),Z2361,Z2361⟩,⟨Z3351,(R Z7092 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1783,(R (R (R Z5668 u36 36) u93 93) u100 100),Z1783,Z1783⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6562 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3637,(R (R Z7500 u88 88) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z531 15),(R Z5033 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2032,(R (R Z5770 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u127 Z2840 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3823,(R Z7611 u122 122),Z3823,Z3823⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z5187 u78 78),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2180,Z5891,Z2180,Z2180⟩,⟨(R u44 Z3087 44),(R Z6893 u70 70),(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨(R (R Z4552 u96 96) u126 126),(R Z7785 u118 118),(R (R Z4552 u96 96) u126 126),(R (R Z4552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4846 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,(R Z5479 u102 102),Z1413,Z1413⟩,⟨Z2401,(R Z6286 u118 118),Z2401,Z2401⟩,⟨Z3451,Z7114,Z3451,Z3451⟩⟩,⟨⟨Z374,(R (R Z4957 u76 76) u102 102),Z374,Z374⟩,⟨Z1885,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2633 113),(R Z6599 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3688,(R Z7533 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5063 u20 20) u36 36) u78 78) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2066,(R (R Z5786 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2884,(R Z6794 u88 88),Z2884,Z2884⟩,⟨Z3868,Z7646,Z3868,Z3868⟩⟩,⟨⟨(R Z967 u81 81),(R (R (R Z5247 u20 20) u93 93) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4660,Z7827,Z4660,Z4660⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4864 u36 36) u100 100),Z173,Z173⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u108 108),(R (R Z6399 u88 88) u122 122),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3496,(R Z7150 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4995 u76 76) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1930,(R Z5732 u96 96),Z1930,Z1930⟩,⟨Z2686,(R Z6647 u118 118),Z2686,Z2686⟩,⟨Z3729,(R Z7554 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z730 15),(R Z5123 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2113,(R Z5812 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z6816 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4008 u96 96),(R Z7671 u118 118),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩,⟨⟨(R Z1153 u21 21),(R (R (R Z5273 u20 20) u36 36) u100 100),(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6062 u70 70),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z6997 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4774 u20 20) u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5441,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2344,Z6117,Z2344,Z2344⟩,⟨(R u63 Z3274 63),(R (R Z7033 u70 70) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4902 u126 126),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1733 u36 36),Z5648,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2537 113),Z6536,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,Z7326,Z3595,Z3595⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2004,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2004,Z2004⟩,⟨Z2767,(R (R Z6711 u118 118) u122 122),Z2767,Z2767⟩,⟨Z3764,Z7594,Z3764,Z3764⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5158 u78 78) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z2147 44),Z5858,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3050 127),Z6871,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R (R Z4152 u36 36) u78 78) u100 100),(R Z7753 u122 122),(R (R (R Z4152 u36 36) u78 78) u100 100),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4827 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,(R Z5462 u96 96),Z1381,Z1381⟩,⟨Z2365,Z6244,Z2365,Z2365⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4926 u20 20) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1788 u36 36),(R (R Z5675 u93 93) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6567 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3644,(R Z7505 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5041 u76 76) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2039,(R (R Z5774 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3831,(R Z7617 u122 122),Z3831,Z3831⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5210 u20 20) u93 93),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2187 u122 122),Z5958,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3093,(R (R Z6899 u70 70) u118 118),Z3093,Z3093⟩,⟨(R (R Z4568 u36 36) u100 100),(R Z7801 u118 118),(R (R Z4568 u36 36) u100 100),(R (R Z4568 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4851 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1422 90),Z5491,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z7129,Z3456,Z3456⟩⟩,⟨⟨Z379,(R Z4964 u76 76),Z379,Z379⟩,⟨Z1896,(R (R (R Z5715 u36 36) u96 96) u100 100),Z1896,Z1896⟩,⟨Z2645,Z6615,Z2645,Z2645⟩,⟨Z3692,(R Z7539 u88 88),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5068 u20 20) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5796 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6799 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3878,Z7653,Z3878,Z3878⟩⟩,⟨⟨Z1006,(R (R (R (R Z5258 u20 20) u36 36) u96 96) u100 100),Z1006,Z1006⟩,⟨Z2241,(R Z6022 u118 118),Z2241,Z2241⟩,⟨Z3182,(R (R Z6970 u70 70) u122 122),Z3182,Z3182⟩,⟨(R Z4692 u126 126),(R Z7831 u122 122),(R Z4692 u126 126),(R Z4692 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4871 u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1624,(R Z5606 u96 96),Z1624,Z1624⟩,⟨(R u49 Z2509 49),Z6414,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3538,Z7155,Z3538,Z3538⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1934,(R (R Z5737 u96 96) u126 126),Z1934,Z1934⟩,⟨(R Z2696 u100 100),Z6662,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3735,(R (R Z7562 u88 88) u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5136 u78 78) u93 93),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2125,(R (R Z5816 u102 102) u126 126),Z2125,Z2125⟩,⟨(R Z2961 u122 122),Z6823,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z4036,(R Z7676 u118 118),Z4036,Z4036⟩⟩,⟨⟨(R u85 Z1168 85),(R (R Z5282 u20 20) u102 102),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2300,(R Z6068 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z7001 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4781 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5447 u93 93),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2350,Z6140,Z2350,Z2350⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7067 u122 122),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1737,(R (R (R (R Z5653 u36 36) u93 93) u96 96) u100 100),Z1737,Z1737⟩,⟨(R u49 Z2543 49),Z6543,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3616,Z7363,Z3616,Z3616⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5022 u76 76) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z2015,(R (R Z5761 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2778 u22 22),(R Z6719 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3794,Z7599,Z3794,Z3794⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5162 u78 78) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2151 44),(R Z5862 u126 126),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3061 127),(R Z6881 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4364,Z7763,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4836,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,(R (R Z5466 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2369,Z6256,Z2369,Z2369⟩,⟨Z3395,Z7103,Z3395,Z3395⟩⟩,⟨⟨Z354,(R (R Z4931 u20 20) u76 76),Z354,Z354⟩,⟨Z1809,(R Z5689 u93 93),Z1809,Z1809⟩,⟨(R u49 Z2606 49),Z6578,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3651,(R (R Z7510 u88 88) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u44 Z574 44),(R Z5049 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z2046,(R (R (R Z5778 u36 36) u100 100) u126 126),Z2046,Z2046⟩,⟨Z2859,Z6741,Z2859,Z2859⟩,⟨Z3847,(R Z7622 u122 122),Z3847,Z3847⟩⟩,⟨⟨Z950,(R Z5215 u20 20),Z950,Z950⟩,⟨(R u44 Z2193 44),(R Z5974 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3119 u122 122),(R (R Z6947 u70 70) u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R (R Z4580 u36 36) u100 100),(R Z7813 u118 118),(R (R Z4580 u36 36) u100 100),(R (R Z4580 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4856 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5506,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6366 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,Z7134,Z3463,Z3463⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1918 u102 102),(R (R Z5721 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6622 u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3699,(R (R Z7544 u88 88) u118 118),Z3699,Z3699⟩⟩,⟨⟨Z689,(R (R (R Z5092 u36 36) u78 78) u100 100),Z689,Z689⟩,⟨Z2096,(R Z5802 u102 102),Z2096,Z2096⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6804 u88 88) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3882,Z7660,Z3882,Z3882⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z5265 u20 20) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u44 Z2248 44),(R Z6028 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3201 u30 30),(R Z6976 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨Z4724,(R (R Z7842 u118 118) u122 122),Z4724,Z4724⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1630 u30 30),(R (R Z5611 u36 36) u100 100),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2515 49),(R Z6442 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3547,(R Z7161 u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5006 u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1938,(R (R Z5742 u96 96) u126 126),Z1938,Z1938⟩,⟨Z2700,(R Z6672 u122 122),Z2700,Z2700⟩,⟨Z3741,(R (R (R Z7566 u88 88) u118 118) u122 122),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5145 u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨Z2986,Z6840,Z2986,Z2986⟩,⟨(R (R Z4076 u76 76) u93 93),(R Z7685 u118 118),(R (R Z4076 u76 76) u93 93),(R (R Z4076 u76 76) u93 93)⟩⟩,⟨⟨Z1192,(R Z5295 u20 20),Z1192,Z1192⟩,⟨Z2318,(R Z6079 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7012 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4749 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26263 ok26263)
