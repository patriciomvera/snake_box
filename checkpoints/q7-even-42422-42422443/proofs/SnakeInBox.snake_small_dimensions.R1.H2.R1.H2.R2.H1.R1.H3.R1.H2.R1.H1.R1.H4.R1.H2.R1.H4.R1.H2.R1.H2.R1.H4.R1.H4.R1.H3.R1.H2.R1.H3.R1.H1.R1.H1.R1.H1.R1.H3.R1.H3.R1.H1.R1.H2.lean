import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s9534 : Store4 := (node (node (node (node (node (lf 90117) (lf 16577650871) (lf 828752499174735908) (lf 90117)) (node (lf 33538930286643) (lf 3162439) (lf 33538930286643) (lf 33538930286643)) (node (lf 1564847) (lf 963869282075836468) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 122609640030268) (lf 7852597349) (lf 7852597349))) (node (node (lf 14698373275) (lf 68727329235005) (lf 990889782341763122) (lf 14698373275)) (node (lf 64325524299813) (lf 3277173) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810635) (lf 138552827412566) (lf 1810635) (lf 1810635)) (node (lf 13282160193960349040680) (lf 122609103437898) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 352291) (lf 1958111) (lf 115455700910148) (lf 352291)) (node (lf 35737953558553) (lf 100059182333976) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995625029) (lf 122605479559188) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980517101) (lf 828743699055034388) (lf 16980517101) (lf 16980517101))) (node (node (lf 33538124898341) (lf 3260709) (lf 33538124898341) (lf 33538124898341)) (node (lf 136902151184567) (lf 1116998268757737512) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 14966226982) (lf 1810525) (lf 1810525)) (node (lf 16846315699) (lf 945837291111743508) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630683653) (lf 16712130745) (lf 945846089486581796) (lf 4630683653)) (node (lf 33538661834773) (lf 3318163) (lf 33538661834773) (lf 33538661834773)) (node (lf 17248559289) (lf 105565330604086) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 14966227004) (lf 7315693637) (lf 7315693637))) (node (node (lf 1810593) (lf 139105000063196) (lf 990893079265771576) (lf 1810593)) (node (lf 101716973740181) (lf 3449251) (lf 101716973740181) (lf 101716973740181)) (node (lf 5302214727) (lf 138555109113976) (lf 5302214727) (lf 5302214727)) (node (lf 15906726059) (lf 122610311299164) (lf 15906726059) (lf 15906726059))) (node (node (lf 1867941) (lf 8658034753) (lf 990907374527807570) (lf 1867941)) (node (lf 66524279136281) (lf 105557411594264) (lf 66524279136281) (lf 66524279136281)) (node (lf 46734814781461) (lf 122606552924196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 6789167512429386874900) (lf 16175194287) (lf 16175194287))) (node (node (lf 1351139265865949226) (lf 3162411) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 136352328261814) (lf 16107044904) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827035) (lf 122607492431922) (lf 1827035) (lf 1827035)) (node (lf 68727597867093) (lf 81371645657108) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10182981059645083369476) (lf 16980599019) (lf 7785185318) (lf 10182981059645083369476)) (node (lf 64324987412501) (lf 3309923) (lf 64324987412501) (lf 64324987412501)) (node (lf 614467) (lf 136352327729216) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 122610311200836) (lf 15906676901) (lf 15906676901))) (node (node (lf 1826971) (lf 2105583) (lf 945857082321043512) (lf 1826971)) (node (lf 99517749035156) (lf 3416479) (lf 99517749035156) (lf 99517749035156)) (node (lf 7583948817) (lf 122605479100436) (lf 7583948817) (lf 7583948817)) (node (lf 1941613) (lf 14966227048) (lf 1941613) (lf 1941613))) (node (node (lf 57727112241189) (lf 17249018097) (lf 57727112241189) (lf 57727112241189)) (node (lf 31339638497305) (lf 1116992771199516696) (lf 31339638497305) (lf 31339638497305)) (node (lf 64327672045589) (lf 122606553202724) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175194349) (lf 828743699323617300) (lf 16175194349) (lf 16175194349))) (node (node (lf 1573038) (lf 3408193) (lf 1573038) (lf 1573038)) (node (lf 1126004372998078618) (lf 1116998268757737516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 1004413779926663224) (lf 876645) (lf 876645)) (node (lf 112434676543674628493180980) (lf 945837293393559572) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 5838921751) (lf 16846119099) (lf 828760195756130354) (lf 5838921751)) (node (lf 31339638464533) (lf 3342697) (lf 31339638464533) (lf 31339638464533)) (node (lf 11953940565910645915652) (lf 1135026961187029076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16510730471) (lf 129757338239046) (lf 16510730471) (lf 16510730471))) (node (node (lf 4362346513) (lf 2056415) (lf 8707854095871248138296) (lf 4362346513)) (node (lf 135252682408119) (lf 98961684070416) (lf 135252682408119) (lf 135252682408119)) (node (lf 14631485651) (lf 1004423673115541524) (lf 14631485651) (lf 14631485651)) (node (lf 13429788193594314358828) (lf 738671706776043540) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 90068884478223274941366282) (lf 3219847) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66524816023593) (lf 864790088797028392) (lf 66524816023593) (lf 66524816023593)) (node (lf 2031830) (lf 14965850150) (lf 2031830) (lf 2031830)) (node (lf 7852679219) (lf 828743702276407316) (lf 7852679219) (lf 7852679219))) (node (node (lf 133053122248883) (lf 3227973) (lf 133053122248883) (lf 133053122248883)) (node (lf 516151) (lf 1135039055815114796) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1062972119954849848) (lf 1990885) (lf 1990885)) (node (lf 16712130791) (lf 6789203550022498926628) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 286725) (lf 2039929) (lf 90167738597412) (lf 286725)) (node (lf 31339638579237) (lf 3293511) (lf 31339638579237) (lf 31339638579237)) (node (lf 11806492703664705601568) (lf 12080283700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 122610311200828) (lf 7047258181) (lf 7047258181))) (node (node (lf 1269909) (lf 68726792364093) (lf 97864320352306) (lf 1269909)) (node (lf 64325524299797) (lf 3309941) (lf 64325524299797) (lf 64325524299797)) (node (lf 1941707) (lf 138553095848026) (lf 1941707) (lf 1941707)) (node (lf 13282196222757368004648) (lf 1004423677276291154) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 88255274378863047984037892) (lf 9445859000902036996286) (lf 115456506216516) (lf 88255274378863047984037892)) (node (lf 66524816023607) (lf 105557411561496) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045651) (lf 122606552662052) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135039063399416036) (lf 81368424169492) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 59927477723179) (lf 3309861) (lf 59927477723179) (lf 59927477723179)) (node (lf 136902151184565) (lf 13825065000) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567320846287716436) (lf 1004403883382341674) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16309182643) (lf 990873288056537108) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630814725) (lf 17249018041) (lf 97864319909926) (lf 4630814725)) (node (lf 64325524299827) (lf 3514795) (lf 64325524299827) (lf 64325524299827)) (node (lf 1153027620231119008) (lf 9150449851752004452406) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 14965850180) (lf 7852564549) (lf 7852564549))) (node (node (lf 1810581) (lf 140754468831452) (lf 101162049568824) (lf 1810581)) (node (lf 99517816152213) (lf 3506553) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899863754) (lf 1004392886789505044) (lf 14899863754) (lf 14899863754)) (node (lf 16040943819) (lf 1062972122370768988) (lf 16040943819) (lf 16040943819))) (node (node (lf 15302295717) (lf 17249050873) (lf 115456506396754) (lf 15302295717)) (node (lf 35737953542185) (lf 136347495268376) (lf 35737953542185) (lf 35737953542185)) (node (lf 64327135158293) (lf 1004413778584485924) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040714415) (lf 765693308298412052) (lf 16040714415) (lf 16040714415))) (node (node (lf 1433647) (lf 3391789) (lf 1433647) (lf 1433647)) (node (lf 136352328261812) (lf 864790088797028396) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827031) (lf 1004423675128807474) (lf 1827031) (lf 1827031)) (node (lf 68727597867061) (lf 909808496374530068) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1474709) (lf 16980599003) (lf 115456506216486) (lf 1474709)) (node (lf 33538930286629) (lf 3178857) (lf 33538930286629) (lf 33538930286629)) (node (lf 1459221260487139394) (lf 138551351017536) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274567) (lf 14966128708) (lf 7047274567) (lf 7047274567))) (node (node (lf 122058542678170) (lf 2105567) (lf 990893079265837112) (lf 122058542678170)) (node (lf 101167217803412) (lf 1080977167783411747) (lf 101167217803412) (lf 101167217803412)) (node (lf 22549495886) (lf 122605479165972) (lf 22549495886) (lf 22549495886)) (node (lf 13429788193594314408036) (lf 129757338304620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 57728185999399) (lf 17249018049) (lf 57728185999399) (lf 57728185999399)) (node (lf 66524279119913) (lf 12885426200) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327135043605) (lf 122606553301028) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 828743699860488212) (lf 17248952557) (lf 17248952557))) (node (node (lf 1966254) (lf 3440961) (lf 1966254) (lf 1966254)) (node (lf 1126004372998013082) (lf 688172) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183)) (node (lf 8121147447) (lf 990873289667346452) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1261038684137005078) (lf 2072701) (lf 97864319991858) (lf 1261038684137005078)) (node (lf 64325255864357) (lf 3178861) (lf 64325255864357) (lf 64325255864357)) (node (lf 1468229558850871362) (lf 16107044948) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 66527500754985) (lf 14966227014) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1581217) (lf 2023663) (lf 990893080876646456) (lf 1581217)) (node (lf 135252682399922) (lf 12885426192) (lf 135252682399922) (lf 135252682399922)) (node (lf 16242098387) (lf 122605479460884) (lf 16242098387) (lf 16242098387)) (node (lf 16175177963) (lf 738671707312914452) (lf 16175177963) (lf 16175177963))) (node (node (lf 90068884532266470469812234) (lf 3277077) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66524816023577) (lf 12080021544) (lf 66524816023577) (lf 66524816023577)) (node (lf 1794139) (lf 122609640030246) (lf 1794139) (lf 1794139)) (node (lf 16577880275) (lf 8707691946493453205524) (lf 16577880275) (lf 16577880275))) (node (node (lf 133053390684339) (lf 3260741) (lf 133053390684339) (lf 133053390684339)) (node (lf 1581247) (lf 810743596075876398) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 122607895478328) (lf 1990891) (lf 1990891)) (node (lf 16712130743) (lf 801730897652367396) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 548869) (lf 66528306077753) (lf 945846087204765732) (lf 548869)) (node (lf 64325255864371) (lf 3211601) (lf 64325255864371) (lf 64325255864371)) (node (lf 11806492703664705568800) (lf 136351522422836) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258149) (lf 14966128700) (lf 7047258149) (lf 7047258149))) (node (node (lf 1810587) (lf 1153060609606910172) (lf 1062947376379822130) (lf 1810587)) (node (lf 64324987297813) (lf 3252619) (lf 64324987297813) (lf 64324987297813)) (node (lf 1941725) (lf 9298276025712291807322) (lf 1941725) (lf 1941725)) (node (lf 7315742795) (lf 122609640210514) (lf 7315742795) (lf 7315742795))) (node (node (lf 88255274414891845003001860) (lf 8658067577) (lf 120954064437316) (lf 88255274414891845003001860)) (node (lf 31339772715033) (lf 136347495235608) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995624981) (lf 1004400584444756004) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194347) (lf 945837291111497748) (lf 16175194347) (lf 16175194347))) (node (node (lf 59927477723173) (lf 3326245) (lf 59927477723173) (lf 59927477723173)) (node (lf 105565532897460) (lf 688168) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353243) (lf 1004423674591936554) (lf 16980353243) (lf 16980353243)) (node (lf 68727597867123) (lf 81370840334356) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 3422724115) (lf 140754200477880) (lf 101159096746022) (lf 3422724115)) (node (lf 29140480991253) (lf 3195235) (lf 29140480991253) (lf 29140480991253)) (node (lf 565315) (lf 9298276005921082507318) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 122609103093828) (lf 7852564517) (lf 7852564517))) (node (node (lf 120957017735316) (lf 2105595) (lf 1062950674377441336) (lf 120957017735316)) (node (lf 101716973625493) (lf 3187075) (lf 101716973625493) (lf 101716973625493)) (node (lf 130856783569098) (lf 122605478920212) (lf 130856783569098) (lf 130856783569098)) (node (lf 16846250155) (lf 122610311397468) (lf 16846250155) (lf 16846250155))) (node (node (lf 30239724216359) (lf 17249050865) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953542169) (lf 864790088797028376) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327672045637) (lf 1004418176631062564) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 801722101559345172) (lf 1974385) (lf 1974385))) (node (node (lf 130854635823274) (lf 3506487) (lf 130854635823274) (lf 130854635823274)) (node (lf 33539064487979) (lf 12214255660) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 105015306780722) (lf 1827023) (lf 1827023)) (node (lf 112434676557187077582389332) (lf 8117513229723985657876) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 3691192343) (lf 16846315707) (lf 801734199945347114) (lf 3691192343)) (node (lf 33538930286613) (lf 3211625) (lf 33538930286613) (lf 33538930286613)) (node (lf 1459221259480481796) (lf 13825114190) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 129757338239044) (lf 7047274535) (lf 7047274535))) (node (node (lf 2214797329) (lf 2056439) (lf 101162854940728) (lf 2214797329)) (node (lf 31339772796967) (lf 196624) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 1004413777510744084) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429734148749317144620) (lf 6567779561946705330196) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 57728185999397) (lf 17248952513) (lf 57728185999397) (lf 57728185999397)) (node (lf 66524279119897) (lf 1116998268757737496) (lf 66524279119897) (lf 66524279119897)) (node (lf 135254830145746) (lf 14965768230) (lf 135254830145746) (lf 135254830145746)) (node (lf 140753663541484) (lf 7748461254658811691028) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1966272) (lf 3178821) (lf 1966272) (lf 1966272)) (node (lf 68723839311917) (lf 16643981356) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 1004423675531460664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 7986667575) (lf 81371645935636) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1532059) (lf 68727329366109) (lf 97864320057394) (lf 1532059)) (node (lf 64325255864341) (lf 3244397) (lf 64325255864341) (lf 64325255864341)) (node (lf 128657491869899) (lf 16912449620) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 122609103339594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 303139) (lf 2023647) (lf 1062950674914705464) (lf 303139)) (node (lf 1515577) (lf 688144) (lf 1515577) (lf 1515577)) (node (lf 16242131155) (lf 1062972117538930708) (lf 16242131155) (lf 16242131155)) (node (lf 139104396091621) (lf 7748371182666264117268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15704899755) (lf 3490073) (lf 15704899755) (lf 15704899755)) (node (lf 66524279021593) (lf 864791188308672552) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398278219) (lf 122610311200806) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880243) (lf 828743703081713684) (lf 16577880243) (lf 16577880243))) (node (node (lf 133053390700723) (lf 3293509) (lf 133053390700723) (lf 133053390700723)) (node (lf 1564859) (lf 819754093865517108) (lf 1564859) (lf 1564859)) (node (lf 133056612319460) (lf 14965850172) (lf 133056612319460) (lf 133056612319460)) (node (lf 16577880279) (lf 801730901410463780) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 2483200005) (lf 13872528070710259515448) (lf 90167738662948) (lf 2483200005)) (node (lf 33538661834789) (lf 3244381) (lf 33538661834789) (lf 33538661834789)) (node (lf 12953526433) (lf 138550545711156) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 129757338239036) (lf 7852630117) (lf 7852630117))) (node (node (lf 1319061) (lf 140754468946140) (lf 101159633649720) (lf 1319061)) (node (lf 101716973740197) (lf 3424633) (lf 101716973740197) (lf 101716973740197)) (node (lf 15839494346) (lf 138554572243056) (lf 15839494346) (lf 15839494346)) (node (lf 7315742763) (lf 122609640308818) (lf 7315742763) (lf 7315742763))) (node (node (lf 1474725) (lf 8658067521) (lf 7785480260) (lf 1474725)) (node (lf 66524279136297) (lf 98959536521240) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327135158341) (lf 122606552842276) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194319) (lf 81371645394964) (lf 16175194319) (lf 16175194319))) (node (node (lf 1351112876580225060) (lf 3162407) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 136351858475188) (lf 1135026961187029032) (lf 136351858475188) (lf 136351858475188)) (node (lf 2072797) (lf 122606955954218) (lf 2072797) (lf 2072797)) (node (lf 68727597867109) (lf 81371645640724) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 5570207763) (lf 16980599027) (lf 115454224400422) (lf 5570207763)) (node (lf 64324987412517) (lf 3228003) (lf 64324987412517) (lf 64324987412517)) (node (lf 581699) (lf 9298140903429819285568) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 122609640030276) (lf 6778560549) (lf 6778560549))) (node (node (lf 1826977) (lf 2105591) (lf 101162854875192) (lf 1826977)) (node (lf 101167217918100) (lf 3219847) (lf 101167217918100) (lf 101167217918100)) (node (lf 15973728463) (lf 1004400583371014164) (lf 15973728463) (lf 15973728463)) (node (lf 15772246187) (lf 129757338239080) (lf 15772246187) (lf 15772246187))) (node (node (lf 10847144907794660253730) (lf 17249050817) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 66524816023605) (lf 864791188308672536) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995510293) (lf 1004423674189283364) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194665) (lf 801722105317441556) (lf 7584194665) (lf 7584194665))) (node (node (lf 16174817455) (lf 3350935) (lf 16174817455) (lf 16174817455)) (node (lf 138001260109995) (lf 12885426220) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 122607895019576) (lf 843877) (lf 843877)) (node (lf 112434528969722038816768052) (lf 945837292588253204) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 5838675991) (lf 16846250171) (lf 828760191998033970) (lf 5838675991)) (node (lf 64325524332597) (lf 3309929) (lf 64325524332597) (lf 64325524332597)) (node (lf 11953940565910645915652) (lf 14630469716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 14966227012) (lf 6912794663) (lf 6912794663))) (node (node (lf 4362346521) (lf 2056431) (lf 945857084602859576) (lf 4362346521)) (node (lf 93696104730989123407757334) (lf 327696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055538446547) (lf 1004418175557320724) (lf 133055538446547) (lf 133055538446547)) (node (lf 13429788193594314407980) (lf 6789140490831622602772) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1400875) (lf 3187075) (lf 1400875) (lf 1400875)) (node (lf 35737953443865) (lf 688152) (lf 35737953443865) (lf 35737953443865)) (node (lf 2040023) (lf 14965833766) (lf 2040023) (lf 2040023)) (node (lf 7852679251) (lf 8117396136133673811988) (lf 7852679251) (lf 7852679251))) (node (node (lf 102816619602099) (lf 3195205) (lf 102816619602099) (lf 102816619602099)) (node (lf 532543) (lf 16912449580) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 122607895380024) (lf 1925349) (lf 1925349)) (node (lf 16712130803) (lf 1062930883705405460) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1794203) (lf 68727329366077) (lf 909824989048946738) (lf 1794203)) (node (lf 33538661720085) (lf 3285391) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906611403) (lf 1135043453861691476) (lf 15906611403) (lf 15906611403)) (node (lf 13282196226605860044900) (lf 1062972121162809418) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 319523) (lf 2023615) (lf 990907372917112900) (lf 319523)) (node (lf 35737953558569) (lf 98959536488472) (lf 35737953558569) (lf 35737953558569)) (node (lf 133055538446547) (lf 105013293514772) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175177957) (lf 738671710534139924) (lf 16175177957) (lf 16175177957))) (node (node (lf 15704998059) (lf 3195173) (lf 15704998059) (lf 15704998059)) (node (lf 106115288719541) (lf 1116992771199516712) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003542139091) (lf 14966128678) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315731) (lf 81371645575188) (lf 16846315731) (lf 16846315731))) (node (node (lf 1482805) (lf 3342661) (lf 1482805) (lf 1482805)) (node (lf 1564855) (lf 105565196386356) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 122609103093820) (lf 7315726437) (lf 7315726437)) (node (lf 16577781975) (lf 828752495416639524) (lf 16577781975) (lf 16577781975))))))
set_option maxRecDepth 524288 in
private def p9534 : Prog := (q (q (ReplayFast.packedGroup 6 0x90a13fc25103a9076e0ef81db0485020e07a8082846f06a402f416384fe058a0a4c149088d08b611b822d03a90a2e10080b8850f096c089428180a2052213fc28704f107d60c7800b03e90526225814907e909be0a3815304de01441f74245848a01441448446843309bc10c83be84df051c0a983bc848b0eec1e1805107c908f61e983dd028e0f52112c22502a6052421b4225886a052c2184219829210220f7c4050776052c20340f78012054c07b41e383c604f208cc18f0231077612481dc83db08ec0aa41dd848a0c4a066c0cd060906de00e8077018906ae0d580db019e0b1a0d5c2c901aa0baa0cdc223043e10ea00dc01b036e081a08cc00b0217077408540f981f204620c0c19503420a4c14b80850422000c08a4175851604520b9c17f0545042e0c7810a82df045c1af410b80160452022c1ab0239004601d810a800f001c0088044822f0aa41ad8175022e00bc1a1816f05520d6c0c2836103ae0d5c0c0821882df0d840508354822f0d840b983570302060c08b827b051e0aa41ad81d702de028c1aa41818012002c017834282eb0d840a3835682e70aa41ad814906ad05be07981ee827f04fc0c9819506c205bc01782b101420df20b7c19506c204fc03f80a5008e0ac209fc281032a04fc0b7815306c105be0ca8361027e00240b78173043104fe0ca816f02e600bc15882a900160d6c1b08147053a045c0cd826e822302ac054801281570d040c5802f06560ccc0c2800b022a09fc13280ab008a028419840ab80a20cb2017c0ab068202ac09f818b03020aac0178121024a0cd4199833d022206940e78225051a05d40f64225807e0cb20bac175052206e410881b303d2044a09fc16b02d2075c0ec8337027e0cba055c02b005f08e4119827d044a09f401780ab038f0ecc1d68223071102ae05580b5843a08841c340ab8756012e10f8382805f0b7c13e818b046608f4081820d005e0eb41ba820506ea08f405c835d061a02d41b580ab038e012a017c233047a040c106818b005e0aa417c82cf05a20ca2167c18b02ba0b3c1c4820506510b3e0c5824104660c2c1d983a1059e0b9c1b3430b840a050c18f42f986de0dcc17c815d06e10be61bc818b048208cc167836305cf075403181cf05f100be01781030466042c0b48325061e0aa416882e706f6050c18c42e782d2036417342df867209f419e8341043a08e41198225067a062c120823303aa073c19341978252065a021c18500850b760c1811485a30e9c1028372856306541a142ab832a0cb2140c19506ad07b612c819e832f065c08d418b87260ec416e818b03da0aac1bb41ed846608f405e8280831703cc1d882b103ae0b440c5811704f60a3c0f682df06160ebc10f8384861704941d442df82ba08741ce8123075d0b760a382b085a305a418b42cf82d205b4160c1af02390ac615483a4855f05ac0b4813e855b08e411982268557002c004835102060cea154c16b02d204e2140c20d050108660b582a5053903ce10182808043086401080f285170a2c0d042a784760752152c20302b10a8e0d281cf0369098e100815480b7092402d425f834e06d212bc193034107d60fa8044849b095c148403d830a097c01e41f584c6084408a41e183c601f207fc0ff01f603920eec24d008502de0f081dc803307d400c80b6854303f400e803283970074079412f839604ba025c0ab009509b60d4805c84bb0974136429f803a00b2145c25904ed07f60fe824283bb0774121425f8346096412f426f808a0936132827e838f05e403c4017802e006a0c8c191009504160e481d481f3084414840f783160a72063c1c703a901ee0f1807a817f031c05f403d807a093202dc0f702090106020805a816f03e405b4045807a011208ac10d0229044e08681128237043c08d425d85160972132c26f04c909ae158826a851f0a7c1504287854a0a1a142c2af050905d61478174851b0a340ba4291852205d2127c0fb049d04fe0f1813e8233043408c406d820201b2095c16d025504be0b6812e817303fc05c40bb81fe02ea0aac16b02a9042e07d810a853b07bc08b82110545035e14e80d6822f043408b429d853a0f140a9840e853b052c0a383c2852b052c21f428982a6052c220428385520a9a063c0c705060b0c06182c08507036c06482dc818f037406380d9059d03c61f9844502921122060c1e3027502fe06080be81af0f1c20981490821031607e80f08183031406b80c105bd031617080c5061502fe16882c5017e0b52140c16b02b1093e127810a84fb064402440f381fa03ca133c1af00bd09860c181a284230a2413e420f841e092c121420f8422083c0be412d82da04b210bc0fd042e0714121424d830a0112013c24d0449008e01180270065096e13c81b9854a0a7208cc18b0012054c08c40118022098414f825a836f097414582aa82e306e40b881b68457065400181a3052a099a096c1cb025908a6114822d04550166031805884af0a24141404f84ae0a02001c003032a013a14ac2ad052509a6156826880b3000c00081a700b1001600281930235096612c8294820702b40234085855a099a041c0f70205010e01e80428103020420b80850806020c20d408187f2025c040809307f90216042809b07f5105e20b83f98832022c05083f8883310040438418882f0ffc20b808f085d) (q (ReplayFast.packedGroup 6 0x2ac09d80790079001e00381d1006e03cc01ec0770079026e03082da8133047c09640978042038c017403d80c20c0a010c02d007a00bc037826d004100f605d8023005e03a40e881d3017609f407e815f03a202ec0e9827d016200f4037826d033208d40e54083848e020a04ac0130035024e09882bc811b00c4072805301ad00b613e807502b200b4092808d01be00ec07d802300120424058829f003e00f40f181ec811b02cc0398101004500b604680750076004c092802d003a08dc010408d824a01d40ac8013022200ec00880ab005a08bc00f813d02a9006e046801b012602741dc4093812e02541df408d8142027c20080a3076d00ae117802a80370264049809b07bd00560f98015003500fe0a5803e8043039c0ac808d0042098a03dc213021500860f1802100f500ae11a823b047e00aa074c0df005d024604881e0819f033c0da40e582920a241f7814707c9036e0c081d481b3066c21e8221087103560c0827e81a7045c1e9810f07b9033e12d8114818f095406340cd825e01ca05dc0fb01750296129825100e9028605283fe805f0334017827d00ea050405040cd805e082c13e8088805f00bc05dc10100e102ae0bd813480ef02ac06d402f805e03ac03b807504a20222055c0d7019a035203bc02f00ea03ac07281d104a207ec0a5815f015602ea017c0cf01d200bc03a807700e100be06780e901a60804017807503a2001c03880d900d901de0e4806d00ee03e408d40db843207ba06ac24501ad034e0ac80cf819e01d41288071011207240df81bb015604da067c023016103361378280811301c4082807480c3022403040b781a602dc0a880f08197032c06780d501b6033206ac0d505c104b60968132827f092c11340d9835a036402f4137829605f209ac179038504ce174818f05c500be05c802f0175030e12480c2814304fc074409f813e02841ee40f1828a04d422140ef826e0c4a06cc0ef0161034e0788133052a02da025c1ab05960334178402b809600aa068c1d5018e0112065c0d101b2032c06982d481b3036418240dd83fe066206cc0dd01b20b320a0c22f054d04fe05c80bb014e03aa094c00b032a014407b40cf857e0b0c06782c481fb02ac058403381fa00ac0198128816b02d409d413785fe07ac1884135829e02da099c0b702a603c2094c21502f9012e02581ff02f9046e1338126822f045c0a781510869045e21981530875043e0a683d6821b01740bb804881f300a40128008814b10bc05283d081ef060c0ba409d813a100a002c1830252001408a40f3815601e2048c02103c5018603080910771030614580c0816f04dc05b83f1029a0f8205bc14102860f9a003c007035d00f6003803c816b001c0ed40ab800e02da03fc0070541008e0038022807f001c1074033800e085a015c00704850026019800782ba02ac087818b000e060c09f800905ba09dc12c802b007e0e7c0e780f3033d00fe01580070012062c16e8275009e04fc01f81cf073204a408d403f805601fc0c58359007e001c0c1813f00120b7413b8259033e09e40dc810d07320e6c0d280f9036501fe003800903160b7413a804f032e05ba015c0b504fa045c003800903160b7413a804f0056065c1a4402b800e00240c582dd04ee0a1403f802b06b204a41a9813501ee067409941178316045c03f40b5831601fc13e8117069501fe003800900fe0b740c5407f84ee0964003816b031604fc1528260800f01fc05a8125000d01fe1c5810f071a01fc1cb81b7072a061c0d28129048208cc0b6818b03aa04fc0e782b30319043e05a8121000d01fe086810f071500ae03f802b06a60e2404f815d068100ae015807f068e02940b0402b80fe02d400380a1014600ac195407f80fe011a0b0c33102bb02d40158006826b075c0ec834d055e0d12098c131062902d60ef82a9016a0e0409a831d04420e9a09ac38f029a0e9a05ac1df026a05a40e3831702ba079409180b502c107961bf82210741071e0a18141072d05860b08123038d04d60b5816906420c8c09a831c83bf058415641b783ae07641c782af06d106be0e9828c82bf06ec0df817c826304c418d4077836e01dc0af4091880602441fd418f82620ada0c6c24d0235060611d8231041905c61ec8051076d00de0ef803682bf08d405d414b83f2066209bc3ed07c6051c07840f983ce079407c40c383e6030c10340d181a20374182407d84aa0042030c07d00c1044601d824e8217077c09b408b807600b2044c08901420182044c089077e022c1da40898112028c1fe40d581aa0b62062c28702e102a60048114811f060c0c0408d840202ea043c1af00b901f604780a1014a0f32030c061011a027c20d406187be021c1e7404b82d607f201ec0b700f900e60b38228806f057c09b4031844a08f2017c0a901d5003e0ca81a0801b00dc01c82b4800f001c1a7818b005e011c13e807f075605fc1c8800905ba00341d6827b053a0a3c02581f0801b00341d640078722063c00580070546042a006c1470019001e003800f06c9003615483a2800f0eb40c6823900620e0c0508065075609b40d4805f00d60d7406282af0746062c09f8051000e04441ba8205045600f2003c0a1031a00340a58006801f01841c1400d801e003414842a38316045e0288116853b07640eb829186d60abc1d1428d83a2) (ReplayFast.packedGroup 5 0x3c05281570302010c181808d05b5003e03e802c8007037401580328003000c1ed83d907a60f0400983b70362003c02383c900020f44057821f00c600f400b8030801f0f6c00783d302fe01240bb805f0002007401b83d10052006410f83d7024e034c160811302b6058a007c3d3076e004c1e0400384fa003c1e9827d00060eda010c25103a2001c010401f800e00bc0848107006e007c00e8025024e03441338073025e0114036400981760022026c0bb01f1010e05d80b4808304bc0384019825e021c0954013839e04a2007c1710781002601781070011001613e802f01f6001407c8126800b02b40178107009200240bb801d00be04840208043003e042408e80d10199000e00d81f480030f9c1fa8001077e061400183f7000e0f7402a83e9032600140d1825704060734016400587d2000c1fb83f505260a5c0278211000a048c1f540038006000402683be800700041df83f5023201441e3400187ea09f41fb81cf04fa0f9c000807300d601d4024817707ea0cfc1e3800307ba041c004812f0017009400f80128007014c047400184fa0fdc1fa817f039a0f9c024817700020f2c1e3819500160f7402980f7001e0a4c086808500d6000a005c05d00de00ba000c27d07ee0fd40bf81cd008e0184000805907ba0f7c05380630016097c076829b04d2006202cc06104fa0fdc1fa817f039a02f41ef806304be0a6c134805900d601f4038406184fa0fdc1fa817f039a0f9c0d380cf00c60f7a026c06507bd00de05d8008804702ec01140118086004403e8231006d010e03a8071039201b201fc0d9085e10a410e842c801700fc1fe804300161072021c40b0846065401f83fd00a206140268425039e068414c82650086019420d404d807e0ff4211840b00a2001c20e81f5010200fe023803f015e0db4011403f84fa10941b6841b007e018c0248103082a05dc02f801d008200a40044041811600ba01fc047084a1074211817f083602b41e7803f04f206e40268041084101360908173083d0106111814f007900fe05483ce807b06240e780c4806f01b4039403584a2008610681d503ee07e40af4019834e010200bc0c10121004e08e8126801b003400980350575004e00682d2800f00840ab8021012e004c00380ff0322082400b8073025e024c00c80770265006603d813902ca04fa00bc1bd03a200fa003c02102ae0084017825301c2025c00980ff0322001c1728017015601cc09d8099016d005e0e880f30135001e0108097005e094c070801301fe064405e8209006e01bc0e88007016a03cc05b806105ae0bf417d8301057200d4026801904ba005a01bc0130322))) (q (ReplayFast.packedGroup 3 0x10ac009840c800f000400383070002011c04a400f800608b4007801b0625003e00e800104360c440ee80ef0032003a00ec2510029005e00180d500fa000c11680170037059c01340178002012c00680170033000c0a080b8802f0bbc17a82f305ee016c139828303d2030c17640018002008c059400f801a0b4c188800f061100560018088801f032400a4005821200ba000c047000a003c0038000801f094401080da800f070401c4001808e09f4002807d0282001413e80230172013405f8001022e00fc18e4003800e00bc007807103a2074c03681a900be06fc01a800302b1003e03a8007800e008c13e80b30036) (q (ReplayFast.packedGroup 1 0x2400681c50015003600181d4800f000c0638040800301f4000801d0196003400b800f000e020c138826b01ea0054038823100da015c0348067084e) (ReplayFast.packedGroup 0 0x10006007c01d8011009a01fc08d400180ea00040038003000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9534 : (runProg 5 (evenMask 217) (s9534,get4 s9534 0) p9534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h68 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u88 (R u70 (R u68 Z391 68) 70) 88)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u67 := (R (R (R (R u68 (R Z188 u66 66) 68) u72 72) u76 76) u84 84)
  have u100 := (R (R (R (R u68 (R Z193 u66 66) 68) u72 72) u76 76) u84 84)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u78 := (R (R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72) u86 86)
  have u102 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u86 86)
  have u14 := (R u78 Z671 78)
  have u108 := (R (R (R u100 (R (R Z1865 u98 98) u99 99) 100) u104 104) u116 116)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s9534 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3063 127),(R Z7237 u122 122),(R u1 Z4 1)⟩,⟨Z1289,Z3642,Z1289,Z1289⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5566 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6512 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3196,(R Z7629 u122 122),(R u79 Z660 79)⟩,⟨Z1306,Z3847,Z1306,Z1306⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5859 u48 48) u112 112),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R Z2670 u36 36),(R Z6628 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3260 127),(R (R Z7756 u98 98) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1400,(R (R Z4924 u76 76) u84 84),Z1400,Z1400⟩,⟨Z2141,(R Z6168 u122 122),Z2141,Z2141⟩,⟨(R u102 Z2793 102),(R Z7056 u83 83),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z1081,Z3493,Z1081,Z1081⟩,⟨Z1427,(R Z5266 u84 84),Z1427,Z1427⟩,⟨Z2348,(R (R Z6292 u83 83) u122 122),Z2348,Z2348⟩,⟨(R u113 Z2956 113),(R Z7131 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u108 Z3107 108),(R Z7282 u122 122),(R u1 Z44 1)⟩,⟨Z1294,Z3756,Z1294,Z1294⟩,⟨(R u88 Z1650 88),(R (R Z5604 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2547 49),(R (R Z6532 u94 94) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R Z3228 u94 94) u122 122),(R Z7639 u94 94),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1317,Z3861,Z1317,Z1317⟩,⟨(R u40 Z1978 40),(R (R Z5871 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2733 113),(R Z6692 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86),(R u63 Z3271 63),(R Z7839 u122 122),(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86)⟩,⟨Z1404,(R (R Z4941 u76 76) u86 86),Z1404,Z1404⟩,⟨Z2145,(R Z6200 u99 99),Z2145,Z2145⟩,⟨(R u127 Z2841 127),Z7070,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z1100 u6 6) u24 24),Z3517,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5307 u48 48) u84 84) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z2977,(R (R Z7144 u99 99) u122 122),Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R Z484 u14 14),(R u127 Z3152 127),(R (R (R Z7361 u83 83) u98 98) u122 122),(R Z484 u14 14)⟩,⟨Z1298,Z3773,Z1298,Z1298⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5748 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),(R Z6556 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z750 79),(R u127 Z3250 127),(R Z7646 u98 98),(R u79 Z750 79)⟩,⟨(R (R Z1339 u94 94) u122 122),Z3875,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u40 Z2040 40),(R Z6128 u94 94),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2753,(R (R Z6708 u116 116) u122 122),Z2753,Z2753⟩⟩,⟨⟨Z974,(R u127 Z3295 127),Z974,Z974⟩,⟨Z1408,(R Z4989 u76 76),Z1408,Z1408⟩,⟨Z2155,(R Z6224 u116 116),Z2155,Z2155⟩,⟨(R u88 Z2889 88),(R Z7107 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z3615,(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z1496 u94 94),(R Z5371 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),Z6464,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z2990,(R Z7162 u122 122),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u15 Z531 15),(R u127 Z3166 127),(R Z7577 u122 122),(R u15 Z531 15)⟩,⟨Z1302,Z3800,Z1302,Z1302⟩,⟨(R Z1737 u38 38),(R Z5846 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2645 u83 83) u99 99) u116 116),(R Z6596 u99 99),(R (R (R Z2645 u83 83) u99 99) u116 116),(R (R (R Z2645 u83 83) u99 99) u116 116)⟩⟩,⟨⟨(R u15 Z766 15),(R u127 Z3255 127),Z7683,(R u15 Z766 15)⟩,⟨(R (R Z1392 u75 75) u83 83),(R (R Z4819 u72 72) u106 106),(R (R Z1392 u75 75) u83 83),(R (R Z1392 u75 75) u83 83)⟩,⟨(R (R (R Z2131 u73 73) u97 97) u106 106),Z6156,(R (R (R Z2131 u73 73) u97 97) u106 106),(R (R (R Z2131 u73 73) u97 97) u106 106)⟩,⟨(R Z2779 u38 38),(R Z7042 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z1046,Z3320,Z1046,Z1046⟩,⟨Z1412,(R Z5224 u84 84),Z1412,Z1412⟩,⟨(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),(R (R Z6260 u83 83) u99 99),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112)⟩,⟨(R u49 Z2921 49),(R Z7115 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z1285 u73 73) u81 81),Z3635,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6488,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3049 127),Z7215,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z3071,(R (R Z7247 u94 94) u122 122),(R u1 Z6 1)⟩,⟨Z1290,Z3649,Z1290,Z1290⟩,⟨(R Z1630 u24 24),(R (R (R Z5568 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6520 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3197,(R (R Z7631 u116 116) u122 122),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1307,Z3848,Z1307,Z1307⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R Z5865 u48 48) u112 112),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R Z2671 u36 36),Z6660,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z887,(R u127 Z3263 127),(R (R Z7758 u98 98) u122 122),Z887⟩,⟨Z1401,(R (R Z4926 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2142,(R Z6172 u83 83),Z2142,Z2142⟩,⟨(R Z2801 u86 86),(R (R Z7058 u83 83) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z1085,Z3495,Z1085,Z1085⟩,⟨Z1433,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1433,Z1433⟩,⟨(R (R Z2373 u14 14) u38 38),Z6304,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7133 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u108 Z3116 108),(R (R Z7331 u83 83) u122 122),(R u1 Z45 1)⟩,⟨Z1295,Z3763,Z1295,Z1295⟩,⟨(R Z1655 u94 94),Z5606,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z6536 u98 98) u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z3229 u94 94) u122 122),(R (R Z7640 u94 94) u116 116),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1322,Z3863,Z1322,Z1322⟩,⟨(R (R (R Z2025 u71 71) u99 99) u104 104),Z6104,(R (R (R Z2025 u71 71) u99 99) u104 104),(R (R (R Z2025 u71 71) u99 99) u104 104)⟩,⟨(R u113 Z2738 113),Z6696,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u86 86),(R u127 Z3291 127),(R (R Z7841 u116 116) u122 122),(R (R (R Z915 u66 66) u81 81) u86 86)⟩,⟨Z1405,(R (R Z4950 u76 76) u86 86),Z1405,Z1405⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,⟨(R u127 Z2852 127),(R Z7081 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z1129,Z3528,Z1129,Z1129⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5329 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6436,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z2978,(R Z7151 u122 122),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),(R u127 Z3153 127),(R (R Z7387 u83 83) u122 122),(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106)⟩,⟨Z1299,Z3793,Z1299,Z1299⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5749 u48 48) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 (R (R Z757 u71 71) u75 75) 79),(R u127 Z3251 127),(R Z7648 u98 98),(R u79 (R (R Z757 u71 71) u75 75) 79)⟩,⟨(R (R Z1340 u94 94) u122 122),Z4637,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z6132 u98 98),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R Z2774 u38 38),(R Z6712 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z979,(R u127 Z3297 127),Z979,Z979⟩,⟨Z1409,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1409,Z1409⟩,⟨Z2156,(R Z6232 u122 122),Z2156,Z2156⟩,⟨(R u88 Z2900 88),(R Z7108 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z3616,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R Z1497 u94 94),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3025 63),(R Z7169 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),Z3177,(R (R Z7587 u94 94) u122 122),(R (R Z590 u4 4) u44 44)⟩,⟨Z1303,Z3810,Z1303,Z1303⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2656,(R (R Z6600 u99 99) u122 122),Z2656,Z2656⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R u127 Z3257 127),(R Z7684 u122 122),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R Z1393 u75 75) u83 83),(R (R (R Z4855 u48 48) u72 72) u112 112),(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u106 106),(R Z6160 u116 116),(R (R (R Z2133 u73 73) u97 97) u106 106),(R (R (R Z2133 u73 73) u97 97) u106 106)⟩,⟨(R u102 Z2782 102),(R Z7043 u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z1048,Z3417,Z1048,Z1048⟩,⟨Z1413,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1413,Z1413⟩,⟨Z2295,(R Z6272 u83 83),Z2295,Z2295⟩,⟨(R u113 Z2952 113),Z7116,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z1286 u73 73) u81 81),Z3637,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6492 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3051 127),(R Z7216 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3086,(R Z7251 u98 98),(R u1 Z7 1)⟩,⟨Z1292,Z3690,Z1292,Z1292⟩,⟨(R Z1631 u24 24),(R (R Z5582 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2545 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R Z3224 u122 122),(R Z7632 u122 122),(R u78 (R u70 Z706 70) 78)⟩,⟨Z1308,Z3854,Z1308,Z1308⟩,⟨(R u102 (R u70 Z1970 70) 102),Z5868,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u49 Z2706 49),(R Z6664 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z888,(R u63 Z3265 63),(R (R Z7765 u98 98) u122 122),Z888⟩,⟨Z1402,(R (R Z4935 u76 76) u84 84),Z1402,Z1402⟩,⟨Z2143,Z6184,Z2143,Z2143⟩,⟨(R u127 Z2834 127),(R Z7062 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z1094,Z3496,Z1094,Z1094⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u102 Z2382 102),Z6336,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z2966,(R (R Z7134 u98 98) u116 116),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z3119 u116 116) u122 122),(R (R Z7332 u83 83) u94 94),(R u1 Z414 1)⟩,⟨Z1296,Z3767,Z1296,Z1296⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6540 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R u127 Z3248 127),(R Z7641 u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1328,Z3866,Z1328,Z1328⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z6108 u83 83),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R u113 Z2744 113),(R Z6700 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z922,(R u127 Z3292 127),Z922,Z922⟩,⟨Z1406,(R Z4968 u76 76),Z1406,Z1406⟩,⟨Z2153,Z6212,Z2153,Z2153⟩,⟨Z2859,(R Z7096 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R Z1181 u71 71) u83 83),Z3578,(R (R Z1181 u71 71) u83 83),(R (R Z1181 u71 71) u83 83)⟩,⟨Z1452,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6446 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z2986,Z7159,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u15 Z518 15),(R u127 Z3163 127),(R Z7422 u122 122),(R u15 Z518 15)⟩,⟨Z1300,Z3794,Z1300,Z1300⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R Z6564 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z763 15),(R u127 Z3253 127),(R (R Z7651 u98 98) u122 122),(R u15 Z763 15)⟩,⟨Z1343,(R (R (R (R Z4747 u48 48) u72 72) u76 76) u112 112),Z1343,Z1343⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R Z2776 u38 38),Z7040,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z985,(R u127 Z3299 127),Z985,Z985⟩,⟨Z1410,(R Z5010 u76 76),Z1410,Z1410⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6252 u83 83) u94 94),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7112,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z3632,(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨Z1515,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3037 63),(R (R Z7171 u116 116) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u79 (R u78 Z647 78) 79),Z3194,(R (R Z7596 u98 98) u122 122),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1304,Z3813,Z1304,Z1304⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z5849 u48 48) u106 106) u112 112),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2665,(R Z6620 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R u127 Z3258 127),(R Z7687 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1394,(R (R (R (R Z4885 u48 48) u72 72) u106 106) u112 112),Z1394,Z1394⟩,⟨(R (R (R Z2134 u73 73) u97 97) u106 106),Z6164,(R (R (R Z2134 u73 73) u97 97) u106 106),(R (R (R Z2134 u73 73) u97 97) u106 106)⟩,⟨Z2790,Z7047,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z3437,(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1414,(R Z5236 u84 84),Z1414,Z1414⟩,⟨Z2300,(R Z6280 u83 83),Z2300,Z2300⟩,⟨(R u113 Z2953 113),(R Z7117 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z1287 u73 73) u81 81),Z3639,(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6500 u94 94) u99 99),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3056 127),(R Z7226 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3094 u44 44),(R (R Z7256 u98 98) u122 122),(R u1 Z43 1)⟩,⟨Z1293,Z3745,Z1293,Z1293⟩,⟨(R u88 Z1649 88),(R (R Z5583 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2546 49),(R Z6528 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z3226 u94 94) u122 122),(R (R Z7633 u94 94) u98 98),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1316,Z3860,Z1316,Z1316⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R Z5870 u48 48) u112 112),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u49 Z2707 49),(R Z6672 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u86 86),(R u63 Z3268 63),(R (R (R Z7767 u98 98) u116 116) u122 122),(R (R (R (R Z911 u66 66) u81 81) u84 84) u86 86)⟩,⟨Z1403,(R (R Z4938 u76 76) u86 86),Z1403,Z1403⟩,⟨Z2144,(R Z6192 u94 94),Z2144,Z2144⟩,⟨(R u127 Z2840 127),(R (R Z7067 u83 83) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z1097 u6 6) u24 24),Z3498,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5306 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6348 u122 122),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z2976,(R (R Z7136 u98 98) u122 122),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R u127 Z3151 127),(R (R Z7356 u83 83) u98 98),(R u1 Z415 1)⟩,⟨Z1297,Z3769,Z1297,Z1297⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5746,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6548 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z746 79),(R u127 Z3249 127),(R (R Z7642 u94 94) u122 122),(R u79 Z746 79)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3868,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2028 u71 71) u99 99) u104 104),Z6120,(R (R (R Z2028 u71 71) u99 99) u104 104),(R (R (R Z2028 u71 71) u99 99) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6704 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z940 u3 3),(R u127 Z3294 127),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1407,(R Z4980 u76 76),Z1407,Z1407⟩,⟨Z2154,Z6220,Z2154,Z2154⟩,⟨(R u40 Z2871 40),(R Z7106 u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u88 Z1217 88),Z3613,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1491,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6452 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z2989,(R Z7160 u116 116),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u15 Z519 15),(R u127 Z3165 127),(R Z7567 u94 94),(R u15 Z519 15)⟩,⟨Z1301,Z3799,Z1301,Z1301⟩,⟨(R Z1736 u36 36),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z764 15),(R u127 Z3254 127),(R Z7677 u122 122),(R u15 Z764 15)⟩,⟨Z1366,(R (R (R (R Z4780 u48 48) u72 72) u84 84) u112 112),Z1366,Z1366⟩,⟨(R (R Z2130 u97 97) u106 106),Z6148,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R Z2777 u38 38),Z7041,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z1023,Z3318,Z1023,Z1023⟩,⟨Z1411,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1411,Z1411⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6256 u83 83) u98 98),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u49 Z2920 49),Z7114,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z1262,Z3633,Z1262,Z1262⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6484 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3045 127),(R Z7172 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u79 (R u78 Z648 78) 79),Z3195,(R Z7611 u122 122),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1305,Z3823,Z1305,Z1305⟩,⟨(R u102 Z1958 102),(R Z5852 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2668 u36 36),Z6624,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3259 127),(R Z7755 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1399,(R (R Z4923 u76 76) u84 84),Z1399,Z1399⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6166 u122 122),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u102 Z2791 102),(R Z7052 u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z3489,(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨Z1421,(R Z5245 u84 84),Z1421,Z1421⟩,⟨Z2327,(R (R Z6284 u83 83) u116 116),Z2327,Z2327⟩,⟨(R u113 Z2955 113),(R (R Z7127 u94 94) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z1288,Z3641,Z1288,Z1288⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5538 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6504 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3061 127),(R Z7227 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9534 ok9534)
