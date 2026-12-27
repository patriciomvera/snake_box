import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s36205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 115461539381318) (lf 57349)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 1044916484390223892) (lf 127005875364007)) (node (lf 614469) (lf 981870486714056732) (lf 8560280157574954451026) (lf 614469)) (node (lf 15906726091) (lf 131948912214080) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3506553) (lf 8559955857719852957704) (lf 2885787659)) (node (lf 133602945179827) (lf 810727102059282448) (lf 945863679390810148) (lf 133602945179827)) (node (lf 64327403610195) (lf 102258876825640) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 981902372551442516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 8707836055084459556872) (lf 810733704834072708)) (node (lf 31339772813353) (lf 1008892084880637976) (lf 8560172049193664806954) (lf 31339772813353)) (node (lf 104575551798932480008470554) (lf 927837186387722286) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 1062924286098661384) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87971467575444) (lf 1080963977066709046) (lf 972885277557686284) (lf 87971467575444)) (node (lf 11806208975238779568160) (lf 1080977167783411736) (lf 129749620408380) (lf 11806208975238779568160)) (node (lf 1153045214564941984) (lf 100063611715638) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 860280998456541222) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3195219) (lf 1044946171204460618) (lf 1204363)) (node (lf 57728185999369) (lf 1135030262339436640) (lf 8117513229723985657876) (lf 57728185999369)) (node (lf 7315628101) (lf 8265069172313467502620) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 927851480038883400) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 123156241842243) (lf 747672308961034248) (lf 3154255887)) (node (lf 64325524299827) (lf 927820693310537744) (lf 1044956066809085988) (lf 64325524299827)) (node (lf 64327672045589) (lf 8053588008) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 8855419057754612645974) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 990873288056143884) (lf 14429642887)) (node (lf 66524816023593) (lf 8053391384) (lf 8117540267814424346674) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 837768491032854580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 6375915532) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 1062964968028782604) (lf 86441664369572614215221262)) (node (lf 13423386818) (lf 119854821228568) (lf 1098999263142838332) (lf 13423386818)) (node (lf 1990819) (lf 927843783054721082) (lf 1990819) (lf 1990819)) (node (lf 3277083) (lf 105014769532970) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 1044956066809110620) (lf 10000343173)) (node (lf 1941675) (lf 981863889643962384) (lf 882796790993436708) (lf 1941675)) (node (lf 647185) (lf 8855419025868775440412) (lf 647185) (lf 647185)) (node (lf 1974385) (lf 9298122893429356281928) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 7969822176946659196936) (lf 9731956873)) (node (lf 134702591025331) (lf 7896134284241535614992) (lf 7969822193439333613606) (lf 134702591025331)) (node (lf 1777753) (lf 1135020364117164072) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 105012488036360) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 810743601377476654) (lf 91263491948556) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 837769590141796376) (lf 7969876246530466807864) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 900818889574252596) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 81370236092436) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 138549404860480) (lf 909808493555646484) (lf 4362346525)) (node (lf 5973286981) (lf 85769960357916) (lf 8707809066472044118084) (lf 5973286981)) (node (lf 16040927463) (lf 9298086856935755857978) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 882810542673657912) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 972852292208394248) (lf 22541666230281)) (node (lf 131403384938639) (lf 702640714760290320) (lf 882806686598234148) (lf 131403384938639)) (node (lf 1728595) (lf 900818886352863272) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1135020364117213262) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 123156241842200) (lf 7969876220142187741192) (lf 12013756563)) (node (lf 101717107957927) (lf 981863891657768976) (lf 8707745999584586399782) (lf 101717107957927)) (node (lf 66526426865689) (lf 123153356161064) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250203) (lf 1004384089891045384) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 1135014320159031342) (lf 945857082320945164) (lf 33537051025421)) (node (lf 68723839311925) (lf 117653516058648) (lf 9002983986652628320312) (lf 68723839311925)) (node (lf 794719) (lf 9298122882434240004148) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 105014500835364) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 1135020366734786638) (lf 8560090972305744085012) (lf 1368227)) (node (lf 127556839309448) (lf 810733702887145500) (lf 1062977062656868422) (lf 127556839309448)) (node (lf 108807456308923179341512744) (lf 963880277192015936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326259) (lf 909834889686761540) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 120952655151174) (lf 90119)) (node (lf 1035923583015338118) (lf 1008926174237950042) (lf 7748515297854340235284) (lf 1035923583015338118)) (node (lf 6241738821) (lf 1134992876326354972) (lf 8560280160873489334360) (lf 6241738821)) (node (lf 16846250187) (lf 1008923970718318656) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3375485) (lf 801715503818375176) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 7896017190651223769104) (lf 1062957271447273508) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 981886979388424232) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 1135024762163740756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 107212853379100) (lf 9003001974662858768392) (lf 810733704834072708)) (node (lf 35737953558553) (lf 95660598951960) (lf 9002839868166017318962) (lf 35737953558553)) (node (lf 121510733439179) (lf 1080959575597416494) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 105013292728332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120956816408724) (lf 1135014320695902262) (lf 1098986069003108364) (lf 120956816408724)) (node (lf 11806492703664705568800) (lf 119852807913496) (lf 1062960569982206012) (lf 11806492703664705568800)) (node (lf 942181) (lf 8265069186607118663734) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 122606687060006) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 1044950569250971730) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1135039060579942512) (lf 8117540251321749930004) (lf 58827831894059)) (node (lf 1695823) (lf 963856087936303132) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 8855365006862502707272) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956871) (lf 107212047712272) (lf 8560036922513145774088) (lf 9731956871)) (node (lf 33538930286629) (lf 1008885487811166224) (lf 1099005860212703268) (lf 33538930286629)) (node (lf 1761367) (lf 963880277192015912) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1008923972329013334) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 10939269160) (lf 91262015537164) (lf 31337759285257)) (node (lf 12416630964) (lf 95663149137944) (lf 9003074055346641010738) (lf 12416630964)) (node (lf 68725987057755) (lf 837768494790950964) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 115455096930316) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 113262784528448) (lf 1062968266563715084) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 1135039055815114776) (lf 972885277557702724) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 1080966172667019322) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 860288695843356722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1062977062656868447) (lf 1105927)) (node (lf 61026049810471) (lf 1134986279256260624) (lf 990883183660941348) (lf 61026049810471)) (node (lf 6510206993) (lf 1008892086491807772) (lf 6510206993) (lf 6510206993)) (node (lf 13577380161132323242088) (lf 9298140907827865796680) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 107212048367632) (lf 9002839845076273135624) (lf 3422724115)) (node (lf 134152768102578) (lf 9298086833846011674640) (lf 882796790993616934) (lf 134152768102578)) (node (lf 48934106603545) (lf 131948912214056) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955258445145505848) (lf 105015306608690) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 927848737299611694) (lf 1044926379994693644) (lf 10537361555)) (node (lf 855786745484361882) (lf 981884780365135896) (lf 9002893914660080746552) (lf 855786745484361882)) (node (lf 68725718556701) (lf 8855364995867386429492) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 882786897200971796) (lf 1958111) (lf 1958111))) (node (node (lf 6509830169) (lf 1080973872671359048) (lf 1044916484390027284) (lf 6509830169)) (node (lf 48933166948361) (lf 783712101364776988) (lf 8707836088069808390212) (lf 48933166948361)) (node (lf 16577781927) (lf 1135009369000935482) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 1044940129259290680) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79790579942186610048679940) (lf 3375473) (lf 666607514057605128) (lf 79790579942186610048679940)) (node (lf 16174669969) (lf 837748699420753936) (lf 1044936275599491108) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 1008905279020367912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 963883578008715342) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 13087211544) (lf 972852292208869384) (lf 1220629)) (node (lf 135802102669479) (lf 1080943083460100112) (lf 9002956955159259398182) (lf 135802102669479)) (node (lf 66526426767385) (lf 138546787581992) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 860288693024784392) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 1062950674377408524) (lf 33537050976269)) (node (lf 11658900736126696767540) (lf 138546787123224) (lf 8707908139066776682552) (lf 11658900736126696767540)) (node (lf 1843423) (lf 8855446060660679245876) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 107764957872164) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348927599102173218) (lf 119857706909780) (lf 828743699994705940) (lf 10773348927599102173218)) (node (lf 1663051) (lf 837755296893321244) (lf 9002956974950468698186) (lf 1663051)) (node (lf 16108036326) (lf 109959216431168) (lf 16108036326) (lf 16108036326)) (node (lf 3473719) (lf 972885284470063172) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 129749620613190) (lf 1106053)) (node (lf 22542605918217) (lf 119854821228611) (lf 8707745989688981749780) (lf 22542605918217)) (node (lf 6241738765) (lf 8043681221830785957916) (lf 9003056061838852423768) (lf 6241738765)) (node (lf 1941613) (lf 1080983764853276736) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3506557) (lf 74771488604168) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 810727105817378832) (lf 1062960569982205988) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 1135009369000722472) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 1135026961187029076) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910023) (lf 981891931620196380) (lf 81366276538380) (lf 1677910023)) (node (lf 66524279136281) (lf 4295295000) (lf 1098976173398392882) (lf 66524279136281)) (node (lf 121510733373595) (lf 8855446057362144362542) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 105014500835340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778273) (lf 927848738104918074) (lf 972888576092618764) (lf 778273)) (node (lf 680003) (lf 138546787287064) (lf 1044950569250865212) (lf 680003)) (node (lf 1925351) (lf 1080963973643927606) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 972882534013272102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 990910678095855704) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 810727101253746704) (lf 8560280123490093989908) (lf 10994736881380117200906)) (node (lf 130856783569098) (lf 85769960718364) (lf 130856783569098) (lf 130856783569098)) (node (lf 16175194319) (lf 1008916274136907848) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 89619861864464) (lf 8560054936911655288840) (lf 13892706443)) (node (lf 64325255864357) (lf 7600959357463881646096) (lf 7231889380094826070054) (lf 64325255864357)) (node (lf 135804250415315) (lf 109959216431144) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 1135024762164019286) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 10939433000) (lf 4697915404) (lf 84626873552489231146975240)) (node (lf 1515702) (lf 98960341893144) (lf 972878680487854136) (lf 1515702)) (node (lf 51133398294557) (lf 98961684168756) (lf 51133398294557) (lf 51133398294557)) (node (lf 909407) (lf 120959097602060) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 117660831105088) (lf 1062977062656868364) (lf 1826971)) (node (lf 1646665) (lf 85766202261532) (lf 7969903274725300846660) (lf 1646665)) (node (lf 7315693605) (lf 900822185693216826) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 945860937054306354) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 74769206706184) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 702640711002193936) (lf 828755793682972708) (lf 11142328850567594819598)) (node (lf 598033) (lf 1134992876326813724) (lf 598033) (lf 598033)) (node (lf 141303419347177) (lf 1080973869785677896) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570256915) (lf 10939072536) (lf 972852292208787464) (lf 5570256915)) (node (lf 1499191) (lf 1080943082922999824) (lf 1044926379994873894) (lf 1499191)) (node (lf 66526426882121) (lf 1080981565829988392) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 12818571334) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 981880387217866798) (lf 1044928579017981964) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 102260219002904) (lf 8707773031077955321912) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1008905279020630068) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 945837291984273428) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813469) (lf 113262784577614) (lf 747678906030800916) (lf 15100813469)) (node (lf 7047028745) (lf 6862999529118679597084) (lf 9003002007648207601732) (lf 7047028745)) (node (lf 66527500754985) (lf 981886981401952314) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 12818366524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 6789068426640514777096) (lf 110510650499205)) (node (lf 32439284441139) (lf 79170474672144) (lf 111055640952868) (lf 32439284441139)) (node (lf 120410953375891) (lf 837769590141796392) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 981897976518230094) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074117) (lf 783715955829489692) (lf 7748542312855034740744) (lf 46730922074117)) (node (lf 135801968418967) (lf 810733698323546136) (lf 8560280133385698639910) (lf 135801968418967)) (node (lf 123159866687688) (lf 837765193840148526) (lf 123159866687688) (lf 123159866687688)) (node (lf 70926889492541) (lf 74773166604296) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85835946946058649289785356) (lf 107214598045750) (lf 111055640952844) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1008916274136809496) (lf 909834881834975292) (lf 532543)) (node (lf 1843297) (lf 9298239976024551850036) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 115455096930340) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 131948912214083) (lf 8117396136133673811988) (lf 1368103)) (node (lf 129207314800843) (lf 8264979100320919928860) (lf 8707854105766852788298) (lf 129207314800843)) (node (lf 1925227) (lf 981897974504865856) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 1044942878508122180) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 972888576562495562) (lf 1597573)) (node (lf 57727112241161) (lf 1080987066810892384) (lf 7748542319452104507412) (lf 57727112241161)) (node (lf 565261) (lf 9298059818845317169180) (lf 9003074078436385194076) (lf 565261)) (node (lf 16175177963) (lf 1135030259721961536) (lf 16175177963) (lf 16175177963))) (node (node (lf 1946296333) (lf 3408255) (lf 1044909887320260616) (lf 1946296333)) (node (lf 31339638579221) (lf 837748699823554576) (lf 990910671452045348) (lf 31339638579221)) (node (lf 48933972254741) (lf 117653516058664) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908754100) (lf 131949449314388) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 882786895388639244) (lf 5838921751)) (node (lf 31339638497305) (lf 117653515862040) (lf 8117477217419641045042) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 7379517383576880857140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 12818284556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 1008908582051905594) (lf 1098989367538040844) (lf 778267)) (node (lf 1613893) (lf 117655797940248) (lf 1062968266563715132) (lf 1613893)) (node (lf 1990891) (lf 8855446061760190873654) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 1098983323579875366) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 1062968266563772504) (lf 4630618117)) (node (lf 12550758539) (lf 900799095143333904) (lf 9003074038853966594068) (lf 12550758539)) (node (lf 1071978770998050958) (lf 8855401011470265925660) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 8043744296414825070664) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 89619862028304) (lf 828737102253850632) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 8855337954478412857360) (lf 9002812839971183280166) (lf 64325524299797)) (node (lf 999917878962176150) (lf 981897974504865832) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 66528306077785) (lf 1080983765390327898) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 123158389325864) (lf 129749620129804) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 1008905279020367896) (lf 1098979471933276216) (lf 32439015923739)) (node (lf 6510321749) (lf 1135006070465888308) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 129755190755340) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 123158389325888) (lf 801722100888141844) (lf 8191210140627507527822)) (node (lf 5973286983) (lf 963856087935942684) (lf 9002920942854914785348) (lf 5973286983)) (node (lf 1892455) (lf 9298059835337991585850) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 1062954527366152242) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 74770817318920) (lf 11208417415)) (node (lf 11745419407) (lf 7895909104260166680592) (lf 972875381952888868) (lf 11745419407)) (node (lf 7584096329) (lf 95665565057064) (lf 7584096329) (lf 7584096329)) (node (lf 1153054011731837160) (lf 981897974504915022) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 113262784528408) (lf 1098953083654209544) (lf 12013707411)) (node (lf 30239992635415) (lf 8855401004873196158992) (lf 7748515307749944885286) (lf 30239992635415)) (node (lf 66526963769429) (lf 1080983764853276712) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 105012487356424) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 101159096745996) (lf 14698373275)) (node (lf 33539064504349) (lf 1135009369000722456) (lf 9002956965054864048184) (lf 33539064504349)) (node (lf 1135030266232520860) (lf 8043744285419708792884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 1044916484390510612) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 1008919579315667022) (lf 8560036929110215540756) (lf 303139)) (node (lf 128106595131529) (lf 810733700471226396) (lf 945866977925742662) (lf 128106595131529)) (node (lf 66528037642281) (lf 9298239979323086733370) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 127550328922172) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109960827576454) (lf 3375481) (lf 7453151213295266594824) (lf 109960827576454)) (node (lf 92487031301390908245950482) (lf 1080943082922639376) (lf 129749620326436) (lf 92487031301390908245950482)) (node (lf 1089990970752647314) (lf 981884780365135912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 9298167932724164952142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 878301993364799516) (lf 8117513223126915891208) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 927827290380009496) (lf 7969822195638356869162) (lf 9076653869361651826838)) (node (lf 15034163400) (lf 1135002771931004974) (lf 15034163400) (lf 15034163400)) (node (lf 68726792364093) (lf 990896930509520904) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 127550328635404) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 113255335444504) (lf 1062957271447273532) (lf 1564859)) (node (lf 123709890961569) (lf 837769594302578742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 127550328922148) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 138551552344148) (lf 882786895388966932) (lf 56628540203047)) (node (lf 981897982089117834) (lf 900805692213428252) (lf 9003074068540780544074) (lf 981897982089117834)) (node (lf 8255266859) (lf 1135020364117164096) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 1098986074036666436) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 115455096930374) (lf 90117)) (node (lf 127005875298439) (lf 1080981571400237142) (lf 1062930883168141332) (lf 127005875298439)) (node (lf 761931) (lf 1008892084880932892) (lf 9003002015344788996178) (lf 761931)) (node (lf 15906726059) (lf 8053751872) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3539321) (lf 8707529810309797806088) (lf 5033271307)) (node (lf 133603213615283) (lf 7379508356586416799760) (lf 972885277557686308) (lf 133603213615283)) (node (lf 48933972369429) (lf 900822184887795752) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 1008923970718318676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771907383428) (lf 927831143905607708) (lf 9002983960264349253640) (lf 85771907383428)) (node (lf 31339772813337) (lf 1080949679992307736) (lf 8117540263416377835562) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 9298086850338686091310) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 1098983321566609416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889489084564) (lf 1080971125167358006) (lf 990899676335603724) (lf 990879889489084564)) (node (lf 11806492703664705601592) (lf 113257751363608) (lf 972888576092618812) (lf 11806492703664705601592)) (node (lf 1153045214564909216) (lf 1135007169977516086) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178765) (lf 860285396503117862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1098989367538212938) (lf 1335435)) (node (lf 10920940896786378440712) (lf 1135030264486920288) (lf 8560235087493820203028) (lf 10920940896786378440712)) (node (lf 6241689613) (lf 8855364982673246896156) (lf 6241689613) (lf 6241689613)) (node (lf 7584211051) (lf 7896134315027861192776) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 7231871349203642138632) (lf 5301739535)) (node (lf 29140480991253) (lf 79170474868752) (lf 1062970465587003428) (lf 29140480991253)) (node (lf 64327135043605) (lf 138546787123240) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 981902374564741206) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 95668450738216) (lf 1044916484389896204) (lf 14429905047)) (node (lf 66524816023577) (lf 138546786926616) (lf 9002983983354093436978) (lf 66524816023577)) (node (lf 1810525) (lf 7379535397975390371892) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 111063492804620) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 1098993765584617484) (lf 1319067)) (node (lf 109964384813188) (lf 1080987063388209176) (lf 1062977062656868412) (lf 109964384813188)) (node (lf 1089999768120737954) (lf 102260219052090) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3375389) (lf 972882534281707562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 1062970465587028060) (lf 13221568645)) (node (lf 1933482) (lf 1008885487810838544) (lf 909818389160312868) (lf 1933482)) (node (lf 6510207049) (lf 981870488727535644) (lf 6510207049) (lf 6510207049)) (node (lf 62129856946281) (lf 8265123239698251857992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 1008913528579162128) (lf 8117396129536604045320) (lf 10805715081)) (node (lf 134702322573461) (lf 8265069165716397735952) (lf 8560118003799113007142) (lf 134702322573461)) (node (lf 53332287348821) (lf 117653516222504) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943288) (lf 12818571276) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 882796790993436684) (lf 6107144219)) (node (lf 102816351084699) (lf 100059853537304) (lf 8117450199120411656248) (lf 102816351084699)) (node (lf 68725987057693) (lf 9298059832039456702516) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 860278798225293332) (lf 2056383) (lf 2056383))) (node (node (lf 6509830173) (lf 138551552344128) (lf 945837291111481364) (lf 6509830173)) (node (lf 7047028805) (lf 1134992876326158364) (lf 9002956971651933814852) (lf 7047028805)) (node (lf 16577798375) (lf 1008908577555513402) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 105015709057080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3342697) (lf 990866690986311688) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 9297861653864642740240) (lf 945857082320945188) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 927840484519739432) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 8043744299713359953998) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 123158389325848) (lf 8560172030501967134728) (lf 14161240211)) (node (lf 101717107957911) (lf 8855446040869469945872) (lf 9002893904764476096550) (lf 101717107957911)) (node (lf 66526963769417) (lf 1135030259721961512) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250171) (lf 860278797419986952) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 837768497676632116) (lf 972878680487821324) (lf 18143888187405)) (node (lf 68723839311901) (lf 123151745286168) (lf 8560280143281303289912) (lf 68723839311901)) (node (lf 778331) (lf 8265123228703135580212) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 105015306240036) (lf 8657838145) (lf 8657838145))) (node (node (lf 1400995) (lf 1135020368882270286) (lf 9002812830075578630164) (lf 1400995)) (node (lf 1044953874296242312) (lf 9297969746852769595420) (lf 1099005860212703302) (lf 1044953874296242312)) (node (lf 108807751456828358694338600) (lf 981894675969933376) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 909834883244310596) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 127556167467078) (lf 155655)) (node (lf 1035927981061849222) (lf 1008926176385433690) (lf 7969876226739257507860) (lf 1035927981061849222)) (node (lf 7315480645) (lf 7600959364060951412764) (lf 8707854113463434182744) (lf 7315480645)) (node (lf 16846250155) (lf 1080981565829988416) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3391869) (lf 828737101985251336) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 8043591143241168617488) (lf 1098986069003108388) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 1008908577555300392) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389300) (lf 1008926169741606996) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966516703364) (lf 963859940924637212) (lf 8707908112678497615880) (lf 98966516703364)) (node (lf 66524816023607) (lf 98959536488472) (lf 990889780730888242) (lf 66524816023607)) (node (lf 138003542139091) (lf 95665565368366) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 81370235961356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017759892) (lf 102265520652346) (lf 127550328717324) (lf 120957017759892)) (node (lf 565315) (lf 123151745450008) (lf 1098989367538040892) (lf 565315)) (node (lf 876647) (lf 927841586850152502) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 882810541465698342) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1062964968028889170) (lf 1089541)) (node (lf 10994520702000933650442) (lf 138549404860536) (lf 8560262109091584475156) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 981870486714220572) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 9298086864632337252424) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 8707610875103090622472) (lf 11745239183)) (node (lf 33538930286613) (lf 1080943082922835984) (lf 1099008059235991588) (lf 33538930286613)) (node (lf 48934106587207) (lf 981894675969933352) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 9298167937122211463254) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 13086752808) (lf 101158828146700) (lf 48929945329673)) (node (lf 12416630964) (lf 95665565057048) (lf 882806686598266936) (lf 12416630964)) (node (lf 53332555816989) (lf 9297996781644673400884) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 118760074313740) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 5637668899) (lf 1098997064119549964) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 138546787581976) (lf 1044942872669372484) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 102262634971194) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 882810542271004722) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1099005860212703327) (lf 2617319431)) (node (lf 61026049810447) (lf 702640709391581200) (lf 1044926379994693668) (lf 61026049810447)) (node (lf 7583948817) (lf 9298167905236374257692) (lf 7583948817) (lf 7583948817)) (node (lf 132507192107241) (lf 8855446071655795523656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 1134996725959720976) (lf 882780298319200264) (lf 5570207763)) (node (lf 1098979476296319124) (lf 963849490866536464) (lf 909818389160493094) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 8053751848) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955257345633878072) (lf 105015709261880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 95668451049518) (lf 1098969576328445964) (lf 10537361547)) (node (lf 1126004372998078634) (lf 1080963973643681816) (lf 972878680487936056) (lf 1126004372998078634)) (node (lf 8389369885) (lf 927840487338524724) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 105013293137940) (lf 1958079) (lf 1958079))) (node (node (lf 4362346513) (lf 1080973874818842696) (lf 1062930883167944724) (lf 4362346513)) (node (lf 57729259970569) (lf 7600842270470639566876) (lf 9002983993249698086980) (lf 57729259970569)) (node (lf 1108016365787996326) (lf 8265105217603160948794) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162411) (lf 1098983324787834936) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 6124985639985762959368) (lf 79791760605864921497911300)) (node (lf 1974417) (lf 79169132494864) (lf 1062950674377408548) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 1080962874132037672) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 9298122896727891165262) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496389) (lf 138551552344088) (lf 1044909887320539144) (lf 15944596496389)) (node (lf 135802102669463) (lf 9298239956233342550032) (lf 8117540261217354580006) (lf 135802102669463)) (node (lf 103972048137830297584173128) (lf 6863008546213539004462) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727732084845) (lf 882810539452432392) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 1080971125033140276) (lf 1098979471933243404) (lf 51129237020685)) (node (lf 11658900734477227950108) (lf 109956800512024) (lf 9003056044246666379320) (lf 11658900734477227950108)) (node (lf 1827035) (lf 1008905280631341108) (lf 1827035) (lf 1827035)) (node (lf 141304157569248) (lf 107758515421220) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10773348921001831055364) (lf 119859854393428) (lf 7453313349478921994260) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 7379535384781250838556) (lf 8117540281008563880010) (lf 6107553867)) (node (lf 131957033582792) (lf 1135017065582231616) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506487) (lf 972885278027612228) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 134153237332038) (lf 1138821)) (node (lf 57727112241189) (lf 119859854639194) (lf 9002893894868871446548) (lf 57727112241189)) (node (lf 7315480589) (lf 8265042150715703230492) (lf 9003074076237361938520) (lf 7315480589)) (node (lf 8389533805) (lf 119854821228608) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624500363) (lf 3539325) (lf 909801896485879816) (lf 13624500363)) (node (lf 1482805) (lf 9297969740255699828752) (lf 972892974139195428) (lf 1482805)) (node (lf 64327672078421) (lf 109955995140136) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187076642734132) (lf 1080987063388209236) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691192343) (lf 1008895937198424092) (lf 747678904554258444) (lf 3691192343)) (node (lf 35737953542185) (lf 109955994943512) (lf 8117450195821876772914) (lf 35737953542185)) (node (lf 138003407855819) (lf 1135002771931463726) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 105014769303564) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 963877535123947578) (lf 990902974870536204) (lf 221207)) (node (lf 1614019) (lf 981902372551442456) (lf 1098993765584617532) (lf 1614019)) (node (lf 1990887) (lf 1135007169977679926) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 972868785353195558) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 990910671653404760) (lf 4630585349)) (node (lf 12550791339) (lf 819734300642705424) (lf 9003001981259928535060) (lf 12550791339)) (node (lf 122059683872910) (lf 1134992876326518812) (lf 122059683872910) (lf 122059683872910)) (node (lf 16175194287) (lf 1080973869248577608) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 107212047908880) (lf 9002776794681489833992) (lf 11745222791)) (node (lf 64325255864341) (lf 900799095949033488) (lf 7453250308979743342630) (lf 64325255864341)) (node (lf 119311441748119) (lf 1135017065582231592) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 8855446081551400173658) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 119857706909736) (lf 111055640756236) (lf 84628054144109948558278664)) (node (lf 1515700) (lf 900818886352863256) (lf 990893079265771576) (lf 1515700)) (node (lf 8389369947) (lf 1008905279020466228) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 120952655151116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 119857706909760) (lf 1099005860212703244) (lf 1237135)) (node (lf 4899528773) (lf 900805692213231644) (lf 8117477227315245695044) (lf 4899528773)) (node (lf 7852564549) (lf 8265042167208377647162) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 972882534818578482) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 747672307484426248) (lf 10134560903)) (node (lf 11745452199) (lf 7379400270195359711248) (lf 93462515236900) (lf 11745452199)) (node (lf 925793) (lf 837765192095219752) (lf 925793) (lf 925793)) (node (lf 16175177961) (lf 9298239987019668127816) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570453523) (lf 95668450738200) (lf 990866690986704904) (lf 5570453523)) (node (lf 31339772796967) (lf 79172890951696) (lf 1062940778772791334) (lf 31339772796967)) (node (lf 48934106505241) (lf 117655797940264) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255135803) (lf 115461539487826) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 981891932828155950) (lf 828760191729549324) (lf 14698111123)) (node (lf 35738222026805) (lf 1008908577555300376) (lf 7969939296925250109496) (lf 35738222026805)) (node (lf 139103322218653) (lf 1080962874132299828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 972882532805312532) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 963883583041880142) (lf 7231871355800711905300) (lf 15100813457)) (node (lf 57730333745161) (lf 810733699129049116) (lf 8707908145663846449220) (lf 57730333745161)) (node (lf 66528037642341) (lf 8855446063959214129210) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 118760074313788) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 666607515668217864) (lf 79174032212100)) (node (lf 63225878470707) (lf 963849490866176016) (lf 118753161871396) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 100059853537320) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 9298140911126400680014) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801155093) (lf 878297595318222876) (lf 8707773004689676255240) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 837755296490422296) (lf 8707908129171172032550) (lf 7010591510958326464662)) (node (lf 15034163414) (lf 8855274920576303972398) (lf 15034163414) (lf 15034163414)) (node (lf 68727329366109) (lf 909832137216704520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 927848737836482614) (lf 115454224334860) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1080973869248479256) (lf 972885277557686332) (lf 516155)) (node (lf 6510321753) (lf 1135006070466347060) (lf 6510321753) (lf 6510321753)) (node (lf 3260675) (lf 118760074313764) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 131954482479188) (lf 8560117993903508357140) (lf 30239724216359)) (node (lf 120410416439435) (lf 8855274910680699322396) (lf 9003002010946742485066) (lf 120410416439435)) (node (lf 7315742795) (lf 1008919572671742016) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 1044942872669577284) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1004421477716131914) (lf 1138823)) (node (lf 31338833158153) (lf 1080987068958376032) (lf 8707773011286746021908) (lf 31338833158153)) (node (lf 893021) (lf 927827290783072284) (lf 9003074085033454960744) (lf 893021)) (node (lf 16980484331) (lf 131949449314368) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 1062924286098178056) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 837748703581650960) (lf 1044953867785797668) (lf 64325255864371)) (node (lf 64327403610133) (lf 119852807749672) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443654324) (lf 1135039055815114836) (lf 16443654324) (lf 16443654324))) (node (node (lf 12282159251) (lf 89620667629596) (lf 909808493555515404) (lf 12282159251)) (node (lf 66524279119913) (lf 119852807553048) (lf 9002920932959310135346) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 8855256909476329340980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 107764957872140) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 188431) (lf 1008913531397734458) (lf 972892974139195404) (lf 188431)) (node (lf 5704851525) (lf 1135024762163740696) (lf 1098997064119550012) (lf 5704851525)) (node (lf 1925315) (lf 1080963974181027894) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 93464864194602) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 1062972122102333528) (lf 2483200005)) (node (lf 15772115115) (lf 927820693310210064) (lf 765703198936973348) (lf 15772115115)) (node (lf 647241) (lf 963856090218020892) (lf 647241) (lf 647241)) (node (lf 16040911023) (lf 8265105225299742343240) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 107212048072720) (lf 7231952413996934955016) (lf 1187857)) (node (lf 64324987297813) (lf 900799098364952592) (lf 828753594928267302) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1008919572671741992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 1080987063925211232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107194376) (lf 131952334995496) (lf 765703198936973324) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 1080962874132037656) (lf 882806686732550200) (lf 67623924949035)) (node (lf 68725987057749) (lf 900818887158333492) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 129749620613132) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 131952334995520) (lf 828743699055018004) (lf 1318945)) (node (lf 7047028807) (lf 981870486713860124) (lf 7969939303522319876164) (lf 7047028807)) (node (lf 7047274567) (lf 8265069188806141919290) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 1062947375842844722) (lf 3260709) (lf 3260709)))) (node (node (node (lf 747680011046158471) (lf 3342691) (lf 882780298318807048) (lf 747680011046158471)) (node (lf 16040452263) (lf 8043483056850111528976) (lf 990889780730806308) (lf 16040452263)) (node (lf 6510157841) (lf 819754091852234792) (lf 6510157841) (lf 6510157841)) (node (lf 1990771) (lf 1008919572671791182) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 13086916632) (lf 882780298453483528) (lf 14161191059)) (node (lf 65424633258023) (lf 963849493148254224) (lf 7969876236634862157862) (lf 65424633258023)) (node (lf 53332287332377) (lf 119854821228584) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598971) (lf 74773166129160) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 1080971124630487086) (lf 882806686598234124) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 109955995140120) (lf 8117540271112959230008) (lf 68723570860085)) (node (lf 138553297944732) (lf 8265105214304626065460) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 1062930883168428052) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 1080977171206242382) (lf 9002758786880050085908) (lf 319523)) (node (lf 128107668906121) (lf 7896017197248293535772) (lf 1044953867785797702) (lf 128107668906121)) (node (lf 62129453998121) (lf 1135009369001230394) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 129749620613180) (lf 3162419) (lf 3162419)))) (node (node (node (lf 109960827576452) (lf 3408249) (lf 7748299118475156291592) (lf 109960827576452)) (node (lf 92487031319405306755432466) (lf 79172890591248) (lf 134148203708452) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 1008906378532012072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1080977168320561230) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 837759151358033948) (lf 9002956938666584981512) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 85767544340504) (lf 8560118005998136262698) (lf 9076653868811560468630)) (node (lf 1794139) (lf 900815588623450158) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 1044940126038065160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 129749620326412) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 963883575726948376) (lf 1098986069003108412) (lf 1564855)) (node (lf 1153045214564942040) (lf 900819985864589366) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 129755190755364) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 981902377450422358) (lf 81368558567444) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 927827290380304412) (lf 8117540285406610391122) (lf 1053955576127045770)) (node (lf 7181262891) (lf 117653516222528) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 1098986069003329604) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 118753631862854) (lf 155653)) (node (lf 819750800901554310) (lf 117660831383638) (lf 1098959680723976212) (lf 819750800901554310)) (node (lf 893003) (lf 1080949679992602652) (lf 9003056058540317540434) (lf 893003)) (node (lf 16040943819) (lf 138546787287104) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3187075) (lf 9002677715489687502856) (lf 5033287691)) (node (lf 133603213631667) (lf 7600869285471334072336) (lf 990899676335603748) (lf 133603213631667)) (node (lf 51132995625029) (lf 927843783054671912) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306045013) (lf 1080981565829988436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 98966516703378) (lf 927848736091652124) (lf 8560280116893024223240) (lf 98966516703378)) (node (lf 66524279136309) (lf 85769960259608) (lf 828760191998033970) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 963865983540953134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 1098953083654496264) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 107214598504502) (lf 1044942872669356044) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 1135020364117164056) (lf 990902974870536252) (lf 96718788228421268288241696)) (node (lf 843877) (lf 8043681236124437119030) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 860288695038050342) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3293523) (lf 972892981051457618) (lf 1335443)) (node (lf 1400875) (lf 131954482544752) (lf 8707809040083765051412) (lf 1400875)) (node (lf 7315431437) (lf 927827293198991388) (lf 7315431437) (lf 7315431437)) (node (lf 7584211023) (lf 8043708267617806041160) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 7969741112153366380552) (lf 5301985295)) (node (lf 64324987412517) (lf 963849490866372624) (lf 1098999263142838308) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 927851479636181032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147479) (lf 9298140915524447191126) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 102265520603176) (lf 1062930883167813644) (lf 963870385950048390)) (node (lf 66524279021593) (lf 837765192095219736) (lf 9003001997752602951730) (lf 66524279021593)) (node (lf 53332555817045) (lf 8264979113515059462196) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 111057050353676) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 109964249595968) (lf 990910671452045324) (lf 1319063)) (node (lf 109964384813188) (lf 123153356161048) (lf 1099005860212703292) (lf 109964384813188)) (node (lf 7315726437) (lf 963872580610555962) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 972870984376451114) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 1098999263142862940) (lf 13221666949)) (node (lf 1433647) (lf 1080943082922508304) (lf 945847186716147748) (lf 1433647)) (node (lf 7583948873) (lf 9298140883638609985564) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 8855419050058031251528) (lf 7584194665) (lf 7584194665))) (node (node (lf 87970662170760) (lf 1080953530431176720) (lf 8560117987306438590472) (lf 87970662170760)) (node (lf 134702591025301) (lf 8855364976076177129488) (lf 8707691956389057855526) (lf 134702591025301)) (node (lf 48934106603593) (lf 119852807913512) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955258445950812216) (lf 105013293342740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 95668450885678) (lf 909818389160312844) (lf 6107389979)) (node (lf 138001260109995) (lf 900819985864507416) (lf 8560172056890246201400) (lf 138001260109995)) (node (lf 8389369941) (lf 927840484922605620) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 81370236289044) (lf 2023663) (lf 2023663))) (node (node (lf 2214797329) (lf 109962102210632) (lf 972858889278357524) (lf 2214797329)) (node (lf 4899512329) (lf 6641611578635998052380) (lf 8117540277710028996676) (lf 4899512329)) (node (lf 15638257831) (lf 1080966172667183162) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 945860937456959544) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 1044909887320064008) (lf 40134926016521)) (node (lf 1433745) (lf 810727101253877776) (lf 972878680487821348) (lf 1433745)) (node (lf 102158438020456222141603906) (lf 98961684070440) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 8265105228598277226574) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 131952334995480) (lf 8707745983091911983112) (lf 14161436819)) (node (lf 135802102669491) (lf 1008885489422041104) (lf 7748542329347709157414) (lf 135802102669491)) (node (lf 53332287234073) (lf 131949449314344) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 860280996443275272) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477269) (lf 98966985769012) (lf 990893079265738764) (lf 33537319477269)) (node (lf 68723570810909) (lf 131948912050200) (lf 8707854095871248138296) (lf 68723570810909)) (node (lf 778327) (lf 8855419039062914973748) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 105015708942372) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 117658683621460) (lf 828743699323617300) (lf 1466531)) (node (lf 127557845983368) (lf 6863008536317934354460) (lf 7969939306820854759498) (lf 127557845983368)) (node (lf 132506789404873) (lf 1008916274136809536) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 945863686705791044) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 127550328922182) (lf 155659)) (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8117450179329202356244) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 900805693018800156) (lf 9003002018643323879512) (lf 5033730061)) (node (lf 15772246187) (lf 117655797940288) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3416479) (lf 74770817515528) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8264952072126085890064) (lf 127550328717348) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1080966172666970152) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 1080983764853276756) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237015) (lf 963877533110681628) (lf 9003056017858387312648) (lf 1237015)) (node (lf 31339772715033) (lf 100059182333976) (lf 1044932977064640562) (lf 31339772715033)) (node (lf 121510733439131) (lf 8265123225404600696878) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 12818087948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 107214866481210) (lf 129749620408332) (lf 270363)) (node (lf 581699) (lf 131948912214040) (lf 972892974139195452) (lf 581699)) (node (lf 942187) (lf 9298086854736732602422) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 882796792805621798) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3539285) (lf 1098993770618060882) (lf 872488965)) (node (lf 10994736881380318601250) (lf 702640708586242064) (lf 8707836061681529323540) (lf 10994736881380318601250)) (node (lf 7449731143) (lf 1008892084881096732) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 963880277192114248) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 9002758780282980319240) (lf 13892722831)) (node (lf 64325524332597) (lf 79172890787856) (lf 6789167522324991524902) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 1008916274136809512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 1080981566367072342) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 109962102112296) (lf 4026826764) (lf 48932092846101)) (node (lf 12416630964) (lf 819754091852234776) (lf 101159767867448) (lf 12416630964)) (node (lf 6241869909) (lf 900818886352961588) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 118753631862796) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 10939433024) (lf 1044956066809085964) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 810733698323644444) (lf 1098986069003124804) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 1135009369000771642) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 882803389875388466) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1099008059235991647) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 6641530507245635469328) (lf 1062940778772611108) (lf 11142112669538808283150)) (node (lf 794697) (lf 1080949680529866780) (lf 794697) (lf 794697)) (node (lf 16175194349) (lf 1008916275747618888) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422740499) (lf 1135014318145765392) (lf 74771488800776) (lf 3422740499)) (node (lf 134152566751380) (lf 981863889644453904) (lf 972868784883204134) (lf 134152566751380)) (node (lf 66526963769431) (lf 138546787287080) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 12818571324) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 107214061338670) (lf 828755793682972684) (lf 12550643867)) (node (lf 1126004372998078618) (lf 100063611633688) (lf 1044936275599605816) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 9298086853637220974644) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 81370236370964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6510092321) (lf 109962102505544) (lf 1098959680723779604) (lf 6510092321)) (node (lf 7047159881) (lf 783712102706954268) (lf 8560280149878373056580) (lf 7047159881)) (node (lf 1908841) (lf 8855401027962940342330) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 107764957872188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 6272559592575707807752) (lf 79791760605869319544422404)) (node (lf 16107552912) (lf 900799095143464976) (lf 1098979471933243428) (lf 16107552912)) (node (lf 102158438020456222074355730) (lf 98964099989544) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 8265123242996786741326) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 89620666974236) (lf 1062924286098456584) (lf 29139004497941)) (node (lf 100617327796375) (lf 1134986279257047056) (lf 8560262118987189125158) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 819750795330633774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727732019261) (lf 882780300131205128) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569877) (lf 1135006073083625524) (lf 107756703416332) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 963880277192015896) (lf 9003074058645175894072) (lf 11658900736126696718364)) (node (lf 1827031) (lf 9298167918430513791028) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 6375915556) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 123156241842260) (lf 7748461254658811691028) (lf 88255274414891845003001860)) (node (lf 7181295691) (lf 837755298235498524) (lf 8707836091368343273546) (lf 7181295691)) (node (lf 15638249672) (lf 113255335444544) (lf 15638249672) (lf 15638249672)) (node (lf 3522871) (lf 990899682979577924) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 134148203995206) (lf 1204357)) (node (lf 31338833174537) (lf 1135026963804553306) (lf 1062930883168223252) (lf 31338833174537)) (node (lf 761925) (lf 8855337961075482624028) (lf 8707908158857985982556) (lf 761925)) (node (lf 13429788193594314408036) (lf 1080987063388209216) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 909820593553129611) (lf 3359103) (lf 972852292208590856) (lf 909820593553129611)) (node (lf 33538930286643) (lf 819734301314039824) (lf 990907372917112868) (lf 33538930286643)) (node (lf 51133264076821) (lf 113254932676648) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576181) (lf 123153356161108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 828743699054886924) (lf 5838675991)) (node (lf 35737953542169) (lf 113254932480024) (lf 9002893911361545863218) (lf 35737953542169)) (node (lf 120410684874907) (lf 6863008549512073887796) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 105015306240012) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 981886984287633466) (lf 1044946171204288524) (lf 221199)) (node (lf 1663171) (lf 1008923970718318616) (lf 990910671452045372) (lf 1663171)) (node (lf 1892547) (lf 8265123229802647207990) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 1044940128051331110) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1044953867785855064) (lf 1409392645)) (node (lf 11745452171) (lf 837748699420622864) (lf 8707908119275567382548) (lf 11745452171)) (node (lf 1071978770998050958) (lf 8043744272225569259548) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 109959216529480) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 8560090965708674318344) (lf 13892706439)) (node (lf 33538661720085) (lf 8043681215233716191248) (lf 801731997163995174) (lf 33538661720085)) (node (lf 135804250415255) (lf 113255335444520) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 1008926171352268890) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 119859854393384) (lf 120952453365772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 98961684070424) (lf 1044936275599523896) (lf 1531963)) (node (lf 6241869853) (lf 1080962874132135988) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 127556167467020) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 119859854393408) (lf 1099008059235991564) (lf 1564823)) (node (lf 57729259987013) (lf 927827290380107804) (lf 8560199085085080240196) (lf 57729259987013)) (node (lf 7852564517) (lf 8855337977568157040698) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 990896933328093234) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 765686706262343688) (lf 11208302727)) (node (lf 11745452175) (lf 7600761199080276983824) (lf 828760191729549348) (lf 11745452175)) (node (lf 794641) (lf 95661806960680) (lf 794641) (lf 794641)) (node (lf 17248952557) (lf 1135017065582624840) (lf 17248952557) (lf 17248952557))) (node (node (lf 10134659219) (lf 107214597963800) (lf 1044909887320457224) (lf 10134659219)) (node (lf 31339772698647) (lf 8043744265628499492880) (lf 1098969576328626214) (lf 31339772698647)) (node (lf 66526426882073) (lf 1135024762163740712) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 120959097626716) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1008901984982138926) (lf 1044932977064558604) (lf 12550627467)) (node (lf 35738222026781) (lf 1080966172666970136) (lf 8117513249515194957880) (lf 35738222026781)) (node (lf 138553499295962) (lf 98964100251700) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067553) (lf 972858889748545556) (lf 8658067553) (lf 8658067553))) (node (node (lf 123156108116112) (lf 981897981551394894) (lf 7748380189865518874644) (lf 123156108116112)) (node (lf 128107668906181) (lf 7379508363183486566428) (lf 9003056050843736145988) (lf 128107668906181)) (node (lf 66527500738601) (lf 9298167921729048674362) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 120952655151164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900799099506311300) (lf 3342709) (lf 7231790284410349322248) (lf 900799099506311300)) (node (lf 92484965266054652776169490) (lf 981863889644093456) (lf 120952453562404) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 900819985864507432) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 8855446074954330406990) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 9002920909869565952008) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 85766202163224) (lf 9003056034351061729318) (lf 9076653869361651925158)) (node (lf 14564376776) (lf 95663149285422) (lf 14564376776) (lf 14564376776)) (node (lf 68727329366077) (lf 945860934235734024) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 107214598209590) (lf 118753161871372) (lf 85837127663781805736280084)) (node (lf 516151) (lf 109959216431128) (lf 990899676335603772) (lf 516151)) (node (lf 106390194929471084095537184) (lf 837769590544482358) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 120952655151140) (lf 3285391) (lf 3285391))) (node (node (lf 25841275035655) (lf 10939727956) (lf 8707691946493453205524) (lf 25841275035655)) (node (lf 129207314768011) (lf 837755300651417628) (lf 8707908148962381332554) (lf 129207314768011)) (node (lf 7315742763) (lf 1080977167783411776) (lf 7315742763) (lf 7315742763)) (node (lf 3244349) (lf 1062957277017636932) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 990902975072010314) (lf 1204359)) (node (lf 57728185999397) (lf 123156242038880) (lf 9002920916466635718676) (lf 57728185999397)) (node (lf 761869) (lf 7896134290838605381660) (lf 761869) (lf 761869)) (node (lf 16980517101) (lf 1135039055815114816) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3506559) (lf 1098953083654012936) (lf 1171471)) (node (lf 33538661834789) (lf 9297996761853464100880) (lf 1062968266563715108) (lf 33538661834789)) (node (lf 64327672045637) (lf 123151745286184) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754100) (lf 138546787582036) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14429642899) (lf 107212853674012) (lf 945837291111350284) (lf 14429642899)) (node (lf 66524279119897) (lf 123151745089560) (lf 8117513246216660074546) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 819754096281436212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703836) (lf 107758515421196) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 778263) (lf 1080966176089964602) (lf 990907372917112844) (lf 778263)) (node (lf 6778691653) (lf 1008926169741606936) (lf 1044956066809086012) (lf 6778691653)) (node (lf 1925283) (lf 1135007169977974838) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 882810541734133802) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 1098997069152944216) (lf 4630683653)) (node (lf 15771984011) (lf 79170474541072) (lf 828753594659684388) (lf 15771984011)) (node (lf 794703) (lf 9298122869240100470812) (lf 794703) (lf 794703)) (node (lf 16040714415) (lf 8855401035659521736776) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140957193) (lf 981874338628845584) (lf 828737102924939272) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 7231952430489609371686) (lf 93091568025198314593337364)) (node (lf 1108007568621101206) (lf 1080977167783411752) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 66528305946681) (lf 9298240000213807661152) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 10939727912) (lf 801731996492808204) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 98964099989528) (lf 7453367412465659838520) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 8265042163909842763828) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 134153237331980) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 131954482479168) (lf 81367887282196) (lf 2214830105)) (node (lf 4899528713) (lf 1008892084880736284) (lf 8117513256112264724548) (lf 4899528713)) (node (lf 7047274535) (lf 8855364999165921312826) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1098983324385181746) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3178857) (lf 74771488407560) (lf 1122313)) (node (lf 96218744414351) (lf 8264843985735028801552) (lf 1098976173398310948) (lf 96218744414351)) (node (lf 7583899665) (lf 837768490630152232) (lf 7583899665) (lf 7583899665)) (node (lf 7852679251) (lf 1080977167783460942) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 117658683621400) (lf 7453367386077380771848) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9298122862643030704144) (lf 8117450189224807006246) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 1135026961187029032) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315739) (lf 860268901815189512) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 95668451344430) (lf 101159767834636) (lf 1286173)) (node (lf 68723570860061) (lf 113254932676632) (lf 8560262128882793775160) (lf 68723570860061)) (node (lf 138553499295900) (lf 8855401024664405458996) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034753) (lf 1098983322371915796) (lf 8658034753) (lf 8658034753))) (node (node (lf 352291) (lf 1080977173353726030) (lf 6789203541226405904404) (lf 352291)) (node (lf 127557845983428) (lf 8264952078723155656732) (lf 1098997064119550022) (lf 127557845983428)) (node (lf 66527500509225) (lf 927851479636181056) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 107764957888580) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1138699) (lf 3424633) (lf 7969660047360073564168) (lf 1138699)) (node (lf 102816619602099) (lf 1134986279256391696) (lf 107756837699620) (lf 102816619602099)) (node (lf 51133264076883) (lf 1080963973643681832) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 9298239990318203011150) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626131) (lf 89620667170844) (lf 8117540244724680163336) (lf 99516339626131)) (node (lf 1515577) (lf 963856087935844376) (lf 972870983906459690) (lf 1515577)) (node (lf 67626072694811) (lf 8855337970971087274030) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419772) (lf 1044909887320743944) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 1008906383028650038) (lf 909834881834975244) (lf 121506572230805)) (node (lf 1564847) (lf 981897974504865816) (lf 118753161953340) (lf 1564847)) (node (lf 1013431976714764448) (lf 981884780365217846) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 129749620613156) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 981902379597906006) (lf 972858889278554132) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 85767544635420) (lf 8707836095766389784658) (lf 1053962173196812426)) (node (lf 16040960235) (lf 119852807913536) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 111063492804678) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 120959097602118) (lf 286725)) (node (lf 1035927981531652258) (lf 1135024766928781398) (lf 7453367392674450538516) (lf 1035927981531652258)) (node (lf 614413) (lf 85769960554524) (lf 9003074072938827055186) (lf 614413)) (node (lf 16040943787) (lf 981902372551442496) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3219847) (lf 747672307484622856) (lf 2885902347)) (node (lf 133603213598867) (lf 810727103401459728) (lf 1044942872669356068) (lf 133603213598867)) (node (lf 64327672045651) (lf 102260219002920) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 117655797940308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966046916740) (lf 89620667334684) (lf 8707854069482969071624) (lf 98966046916740)) (node (lf 35737953558569) (lf 1134992876326060056) (lf 8560118010396182773810) (lf 35737953558569)) (node (lf 104576584825607806998102042) (lf 1008901980485746734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245805) (lf 1099000913752653832) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120957017759898) (lf 1135007172595253302) (lf 1062957271447273484) (lf 120957017759898)) (node (lf 11806492703664705601568) (lf 117653516222488) (lf 1044946171204288572) (lf 11806492703664705601568)) (node (lf 876645) (lf 8855337975369133785142) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 105014501015590) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3342675) (lf 972892974609006674) (lf 1597587)) (node (lf 32438747488267) (lf 1135039058432458864) (lf 9002956945263654748180) (lf 32438747488267)) (node (lf 7315628045) (lf 9298086840443081441308) (lf 7315628045) (lf 7315628045)) (node (lf 7584210991) (lf 8265069196502723313736) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 89619861667856) (lf 8117315064743311228936) (lf 9731956875)) (node (lf 64324987412501) (lf 981863889644290064) (lf 1062977062656868388) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 109956800512040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 8855446079352376918102) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301653) (lf 107214866432040) (lf 1098959680723648524) (lf 31337759301653)) (node (lf 94300641436780481776877608) (lf 95661806960664) (lf 9003056040948131495986) (lf 94300641436780481776877608)) (node (lf 6510321755) (lf 8855274923874838855732) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 115461539381260) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 113260637044800) (lf 1044953867785797644) (lf 1319055)) (node (lf 13222035588) (lf 131949449314328) (lf 1099008059235991612) (lf 13222035588)) (node (lf 7852597349) (lf 1008908577555349562) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1044940128319766570) (lf 3473693) (lf 3473693)))) (node (node (node (lf 107762072748165) (lf 3318163) (lf 1062977068226936936) (lf 107762072748165)) (node (lf 25841409253391) (lf 79172890460176) (lf 972868784883023908) (lf 25841409253391)) (node (lf 7584096335) (lf 8855446047466539712540) (lf 7584096335) (lf 7584096335)) (node (lf 8657969257) (lf 981894677983346760) (lf 8657969257) (lf 8657969257))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 8707691939896383438856) (lf 1204243)) (node (lf 101167217918100) (lf 927820696129224720) (lf 9002839861568947552294) (lf 101167217918100)) (node (lf 66526426882133) (lf 123151745450024) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 105014769737770) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85232590957988797898440714) (lf 107214061174830) (lf 990883183660941324) (lf 85232590957988797898440714)) (node (lf 138001260044443) (lf 927841584031383576) (lf 8707746009480191049784) (lf 138001260044443)) (node (lf 6241820701) (lf 8265069185507607035956) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 882810540257738772) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 1008916278633300040) (lf 990873288056274964) (lf 4362346521)) (node (lf 57730333745221) (lf 6862972507520915324956) (lf 8560262135479863541828) (lf 57730333745221)) (node (lf 16040911015) (lf 102262635135034) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 990896933730746424) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 1062924286097981448) (lf 40134926082057)) (node (lf 1974447) (lf 819734300642836496) (lf 990893079265738788) (lf 1974447)) (node (lf 102157552558725185994768402) (lf 963869282075574312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 8855401038958056620110) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 131954482479128) (lf 9002893888271801679880) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9298167898639304491024) (lf 8707773021182350671910) (lf 101717107859607)) (node (lf 66526963769369) (lf 1135039055815114792) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 860285394489851912) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537319477261) (lf 1008905283517022260) (lf 1044936275599491084) (lf 33537319477261)) (node (lf 11658630518499585720348) (lf 8053587992) (lf 9003002001051137835064) (lf 11658630518499585720348)) (node (lf 778319) (lf 981883682867068980) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 12818284580) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773132748219717271556) (lf 117660831105108) (lf 7231952420594004721684) (lf 10773132748219717271556)) (node (lf 1044953874296242312) (lf 7896026204447548293148) (lf 8117513259410799607882) (lf 1044953874296242312)) (node (lf 131957033582792) (lf 1080973869248479296) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424567) (lf 945863680263340100) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 129755190755398) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 119854821228579) (lf 8560172037099036901396) (lf 31338833174565)) (node (lf 7315628107) (lf 7896107269240841109532) (lf 8707908156658962727000) (lf 7315628107)) (node (lf 9224444023324234301610) (lf 1135024762163740736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3441021) (lf 882780298319003656) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 8855247882485865283600) (lf 990902974870536228) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 102262634922024) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 119854821228628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677910035) (lf 981874339434151964) (lf 9003074032256896827400) (lf 1677910035)) (node (lf 66524279136297) (lf 102258474024984) (lf 1062947375842558002) (lf 66524279136297)) (node (lf 138003542139083) (lf 981880384332185646) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 6375637004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 927843788759089210) (lf 945866977925742604) (lf 270359)) (node (lf 614467) (lf 8053751832) (lf 990907372917112892) (lf 614467)) (node (lf 106994141370981130044981282) (lf 1008906378532257846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 945860936248999974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1098993765584724050) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 79167521751056) (lf 9002983966861419020308) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 1080949679992766492) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 981894675970031688) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 7231889363602151653384) (lf 11745222795)) (node (lf 31339638464533) (lf 1134986279256588304) (lf 765703200144965670) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 1080973869248479272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 9298239994716249522262) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 113262784528424) (lf 107756703219724) (lf 48932092846089)) (node (lf 12416630964) (lf 837768490630152216) (lf 945857082320977976) (lf 12416630964)) (node (lf 68725718605909) (lf 927840484519837748) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 122610042732556) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 13086916672) (lf 1062970465587003404) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 837755296490520604) (lf 7748542345840383574084) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 7600959380553625829434) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 105015306403890) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 666607512983797768) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 6862891436130552741904) (lf 1098969576328445988) (lf 11142328850567594852366)) (node (lf 925769) (lf 9298239962830412316700) (lf 925769) (lf 925769)) (node (lf 16175194345) (lf 9298167929425630068808) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422773267) (lf 89620666875928) (lf 909801896486076424) (lf 3422773267)) (node (lf 134152768102548) (lf 1008885487811330064) (lf 990883183661121574) (lf 134152768102548)) (node (lf 53332287348761) (lf 1008923970718318632) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 107764958093380) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 93462515236876) (lf 14698127515)) (node (lf 1126004372998013082) (lf 102258876825624) (lf 8117477220718175928376) (lf 1126004372998013082)) (node (lf 123709890977949) (lf 963869282075836468) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 909808494965243924) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 1135017070347386952) (lf 6789149498030877360148) (lf 10805813393)) (node (lf 5973286921) (lf 6715425576528734748700) (lf 8707854102468317904964) (lf 5973286921)) (node (lf 66528037642343) (lf 8855419042361449857082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260715) (lf 107758515421244) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 6567707497755597504520) (lf 110510650499207)) (node (lf 1466419) (lf 927820693310341136) (lf 107756703416356) (lf 1466419)) (node (lf 133605361377491) (lf 1135006070465789992) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 8855419053356566134862) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 107212853018652) (lf 1098953083654291464) (lf 46731190542357)) (node (lf 135801968418983) (lf 85764591550488) (lf 8707836071577133973542) (lf 135801968418983)) (node (lf 123709622509769) (lf 837765192497971246) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926889558077) (lf 105012487831560) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569869) (lf 100066497396790) (lf 4698112012) (lf 51131384569869)) (node (lf 1564735) (lf 981894675969933336) (lf 107756837699644) (lf 1564735)) (node (lf 1827023) (lf 1080962874669400116) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 111057050353700) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927598900822020) (lf 123158389325908) (lf 7969822183543728963604) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 7896044218846057807900) (lf 9002983996548232970314) (lf 99740291233317385788735498)) (node (lf 16108036296) (lf 963883575726948416) (lf 16108036296) (lf 16108036296)) (node (lf 3277113) (lf 990899676537126980) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 972888583004946506) (lf 1335429)) (node (lf 57728185999399) (lf 1135026965952036954) (lf 1098959680724058132) (lf 57728185999399)) (node (lf 892997) (lf 900805695434719260) (lf 9003056064037875679324) (lf 892997)) (node (lf 139104396091627) (lf 123153356161088) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946263563) (lf 3383707) (lf 990866690986508296) (lf 1946263563)) (node (lf 31339638579237) (lf 819734305072136208) (lf 1098993765584617508) (lf 31339638579237)) (node (lf 64327403610181) (lf 5637668904) (lf 64327403610181) (lf 64327403610181)) (node (lf 16913441010) (lf 1135030259721961556) (lf 16913441010) (lf 16913441010))) (node (node (lf 3691175955) (lf 1080953531236483100) (lf 81367887151116) (lf 3691175955)) (node (lf 66524816023605) (lf 5637472280) (lf 1098976173398474802) (lf 66524816023605)) (node (lf 138003407855771) (lf 819754092523339828) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975724) (lf 105015708942348) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 516123) (lf 981891933633462330) (lf 1062960569982205964) (lf 516123)) (node (lf 1728707) (lf 1080981565829988376) (lf 1044953867785797692) (lf 1728707)) (node (lf 1892515) (lf 981884782378696758) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 1062954526560845862) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1062968272133914712) (lf 2483134469)) (node (lf 15772016811) (lf 79169132363792) (lf 9003056024455457079316) (lf 15772016811)) (node (lf 130856783569038) (lf 8265105201110486532124) (lf 130856783569038) (lf 130856783569038)) (node (lf 16040943791) (lf 1135017065582329928) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 9002812823478508863496) (lf 13892968591)) (node (lf 64325524299813) (lf 8265042144118633463824) (lf 7453286337776762372134) (lf 64325524299813)) (node (lf 1108007568621101266) (lf 963883575726948392) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 70926621122665) (lf 9298167939321234718810) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252196339615170568) (lf 123156241842216) (lf 127550328438796) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 963869282075574296) (lf 1062950674377441336) (lf 33539064487979)) (node (lf 68725718605853) (lf 98964100087860) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 127550328922124) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 123156241842240) (lf 747678904554389524) (lf 1564815)) (node (lf 40136939708425) (lf 85767544438812) (lf 8707773037675025088580) (lf 40136939708425)) (node (lf 6778560549) (lf 900822188109135930) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 1044940128856637490) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 828737101985054728) (lf 11208351879)) (node (lf 16040452267) (lf 702640712344371216) (lf 97860561813540) (lf 16040452267)) (node (lf 925713) (lf 95663149137960) (lf 925713) (lf 925713)) (node (lf 17248952553) (lf 963883575726997582) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 13086752792) (lf 1062924286098374664) (lf 10403094675)) (node (lf 65424767508519) (lf 8265105194513416765456) (lf 7453367402570055188518) (lf 65424767508519)) (node (lf 53332287332425) (lf 1008926169741606952) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599019) (lf 129755190755423) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 1098976173398310924) (lf 14698111115)) (node (lf 68723839311931) (lf 102262634922008) (lf 8560235107285029503032) (lf 68723839311931)) (node (lf 123160135155868) (lf 1135006070466052148) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067521) (lf 990873288258060308) (lf 8658067521) (lf 8658067521))) (node (node (lf 1335331) (lf 1008919577168183374) (lf 8117315071340380995604) (lf 1335331)) (node (lf 119310502109321) (lf 7600869292068403839004) (lf 9003074065242245660740) (lf 119310502109321)) (node (lf 66528037642313) (lf 1080966173204283450) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 127556167467068) (lf 3506479) (lf 3506479)))) (node (node (node (lf 109960357789828) (lf 3252619) (lf 666607516339306504) (lf 109960357789828)) (node (lf 92487031319406406334308386) (lf 1008885487810969616) (lf 127550328635428) (lf 92487031319406406334308386)) (node (lf 1089988771729391762) (lf 963870381587218472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 1008919574282502222) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 819744752848519196) (lf 7969939270536971042824) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 900805692213133336) (lf 801734196187250730) (lf 9076653869361651925142)) (node (lf 123159866687688) (lf 95665565204526) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329235005) (lf 972852292678778888) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 120952453562380) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1135017065582231576) (lf 1044942872669356092) (lf 516143)) (node (lf 141302345474265) (lf 8855274924974350483510) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 127556167467044) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 13087211604) (lf 9002839851673342902292) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 9297996768450533867548) (lf 9003056054142271029322) (lf 1053962173398212802)) (node (lf 7449960491) (lf 113257751363648) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 1062957271447494724) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1044946177043005514) (lf 1335431)) (node (lf 57727112224777) (lf 123158389522528) (lf 7969939277134040809492) (lf 57727112224777)) (node (lf 892941) (lf 8043708243428550230044) (lf 892941) (lf 892941)) (node (lf 138554573168874) (lf 138546787582016) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1140973575) (lf 3539327) (lf 6789149491433807593480) (lf 1140973575)) (node (lf 33538661834773) (lf 900799095143661584) (lf 1098997064119549988) (lf 33538661834773)) (node (lf 51132995510293) (lf 131948912050216) (lf 51132995510293) (lf 51132995510293)) (node (lf 16913440948) (lf 8265123247394833252438) (lf 16913440948) (lf 16913440948))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 972858889278226444) (lf 12282159239)) (node (lf 35737953443865) (lf 131948911853592) (lf 9002956961756329164850) (lf 35737953443865)) (node (lf 9224371956933029609626) (lf 9297978767246163886132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204256988) (lf 12818366476) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778255) (lf 1080971125435793466) (lf 1044950569250865164) (lf 778255)) (node (lf 97926681115941660810297348) (lf 1080983764853276696) (lf 1062970465587003452) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 900822184887844922) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 882798991828877354) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 1098997064119607384) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 963849490866044944) (lf 91263491948580) (lf 8633913991695749628042)) (node (lf 925775) (lf 8265123215508996046876) (lf 925775) (lf 925775)) (node (lf 8855513644349823500462) (lf 963880279473832008) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 981891930814890000) (lf 7748461248061741924360) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 927820693713305616) (lf 7748461264554416341030) (lf 101716973740181)) (node (lf 1108007568553951382) (lf 113257751363624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 1135039055815180400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946378251) (lf 138549404860456) (lf 828753594659684364) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 1135006070465789976) (lf 7748515317645549535288) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 8855337974269622157364) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 134148203995148) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 13087211584) (lf 882786895388770324) (lf 2214830097)) (node (lf 57729259986953) (lf 1080949679992406044) (lf 8560235113882099269700) (lf 57729259986953)) (node (lf 6912794663) (lf 927843785873408058) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 105015708975160) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 909801896485683208) (lf 13745036271621)) (node (lf 131403384971431) (lf 8855139796094808195088) (lf 101159096746020) (lf 131403384971431)) (node (lf 7584096273) (lf 98960341893160) (lf 7584096273) (lf 7584096273)) (node (lf 7852679219) (lf 113257751412814) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 117660831105048) (lf 7748515291257270468616) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8265123208911926280208) (lf 8560172046994641551398) (lf 93696104730989123407757334)) (node (lf 48933972287513) (lf 1080987063388209192) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315707) (lf 666607518017028104) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 1135002774548742190) (lf 909828284765110284) (lf 15944730714125)) (node (lf 35738221977629) (lf 5637668888) (lf 8707836081472738623544) (lf 35738221977629)) (node (lf 1826911) (lf 963869284357554228) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1098959680724262932) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 113262784872526) (lf 801722101559345172) (lf 417827)) (node (lf 118760746287240) (lf 8855247889082935050268) (lf 1062970465587003462) (lf 118760746287240)) (node (lf 108807751488355205487820872) (lf 109956800512064) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 107758515437636) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 8117233999950018412552) (lf 1812045835)) (node (lf 100617462112403) (lf 783705505637187600) (lf 909834881834975268) (lf 100617462112403)) (node (lf 48933972369477) (lf 100063611633704) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 1135020364117508174) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626117) (lf 107212853215260) (lf 8560262102494514708488) (lf 99516339626117)) (node (lf 35737953558581) (lf 981870486713761816) (lf 1044928579018129450) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 9298059828740921819182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 1062954524547579912) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 1008913531129298998) (lf 945863679390810124) (lf 121506840682645)) (node (lf 70922862567481) (lf 1008919572671741976) (lf 127550328717372) (lf 70922862567481)) (node (lf 9445746397716005191840) (lf 1080963973643763766) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 134148203995172) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360903) (lf 1008923975214694486) (lf 990873288056471572) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 963856087936139292) (lf 9002984000946279481426) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 123151745450048) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 111057050353734) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p36205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474aa9bc53d2a1154d60e08355028205d2a99c48f277954c6251848f277d54be0ab80a7037154b63ad85652a56118c41d883d112e22344248831296a063c25647ab900e1eaaa84c1cd2a1154ae0a286d308c6140aa94c6db069553cea799281237e122494243a580860e92a93c5c50bd9549627084d9098e2e52a90d3c72456127ca044c738c5e18b42d14b43909a21f643f887c961b15840e1853d0ae9249e4938b4316220c2c5864b4386460c446394927864a0c3c1908b4291df23bc49589392a42249aa8ed51d1c01548e86a906502d24202a90c3552a11547670584631c21418ea8e906302da05bc8275063a0fe05a4831551f8b8a17a2a8ed07320b205ac869551b80aa54660208072aa2f484c9e584832785360691993d1091a500a23bc67708ed2d366c08b4caa2b052c0c055138eca187438b52e98ada1abc25e52e3a3b64ba424692e2aa2348149c9848d26f511de0728476aa1f2dd40308abaaa1b151c29c8c48aa172d9c1aa8b56a2e745cc88b848d22d954262b087630aea526c1c35507872a18342d1434d86f20d326c0cd81063e0c2463f4d8199420c346c04b4d969a2c841838b66aa0b036c23c54fda9f653f2a81c0410206540600e8072a9ff15b42b484f2a9fb015410554fb8b92171c3a6427983be09e2a7ccc311b8e0d5470154f7872e036c23b54f58db60d32a79d4f3238612148e354f3893e123494a54938eca524aa78c39708ed53be430877f908e1dfaa76c92f11b20c7c4d454eb808201daa74c2f9023e01daa73d3ad08564ee2a72c1e10b8a081aa71c0a104a10d3e1bc834ea9c30de436d834ea9bf05340c354dd8ea21a0c37f54db8b52178aa6cc63b0c6e168aa6bc1dd010208c22c1c7690b055356a6a93c7077e4ea2a6ac3cb076e4f6aa69c4e91c75534626a84cf09a63932a66d4cd025e04ac88a54cda2c604a488f54cba99653348c1840b235d5336a6594cd0812461aa67c3cb0b520e7aa66c40f2997465c8c9842122f9347620e8419080e4eca596d437165a532c68b83231a39532e18483111a6d2cb6a1b8b3d165a0c2c59854c986f219a43368350a98f104420693cea98b0de4334866d0695530e0ee808904612036423880ca983032c01d82bb091e5164a5fd45101f11e4e4238792a97b195c327874ca213203c3cac7f90f2943e687c84a1091243ea87cd0f9091e4422a5dc5910b261b9aa5cc0f502e952de3a187410e7e080417d81b304c552d626c8574886b15a40568434a9671d5c1c254b18f961ed2a57c089045d1f6e44287daa95b02b406254aba956086c10a9240a9574af41089260a95352a42da85b127ad52a694485ad25150b761ba82dca9330dc4a4c54a78ff61f4644b87d0a94b06a40db80c48f4b22343d254a38d4e525aa50c6d70daa168a104c1e10411527e36c85510e3510e62b780b7087152762a8871ca937200c427c851109d52660e68388a92f0dd40f9862704a2066c16f54958da6051419f54938c5a1d32a48c56b06f21b943a643a3808a0e8aa47c67701ca0a320c5c6670d3506260c481a3031552362d581eca91716fc02783aea913023c2cb85950b2208fc0a88028a90f0844a42c1eb290701ac443c7b70efb221c3be5481882e4d7aa3fc15d09f651f6374855aa8f707643da880910ba07b41cf86870bc551e636d874ca8ef4d7c20f9162a8eb20bc44b8796a8e7087c0355471843e07aaa37c41f26bd51b620c9162a8d710649a054698de6128434841e983b207a20f7c1d9006e07baa33c1d928cb0adc0f7486590ee2192a31c2b728c31bd4348545f8d66048c17b545d83b207ba328c6510c961d32a2dc48f019603eaa2cc5b5057607baa2bc6b3024612eaa2ac1c3034215d43d688971091514e07d94518f761e464338790a89f0454352944d82721b24a25c79d10a22202a24c3db00f1042e1ba81130d4e0b7c36487e5112e21e2082c6d90a3901ee0858015020901e603d801100f1511e2b48582a8870e54a2154458b8a0b9c02c820a8203035c08054438c1a024c1fd544187260f541d254338b4618fc334874c8b17162c2f040d781ae03540dc471f8ade10e631e84388e3b1c7439a871e9033079416194328f8f15bc21a47798ef21f1a408c84710311dbe3b78810800f001c00282a12881208e1c983a68f9722143e547758eea208a42fc5bb07591dc63b8885ea8830cdc32f827a8fbf1dd43ef48138ee2204a3eec39307491f0e44387c28f8322143e047cd8fba21dc3e6478990da1e22a1fc11d024200a2a1ec11f023600a2a1dc6d9029e14721c3c371070d50e60458255047d50dea1b9439063a0c145a15439a86e36041818b66a86f0c5c17f8315169950d626d84d909862e62a19c0d90cda0a32a18c1a50356061a9a7d431268610349a754318822108c99e542f8296053c1fe542da85a4d44212933ca85b104c20693468e771cf439d817d02fe06e2a15c1a7035a061a9cfd42b22f6108c9cf542b884a10848bb5429876a0f2c1e390e883d707640f55427a852509ca15927b052e4c42a14d429055a0a54154925ca8570a6c1589256a84f509ca14d42905420adc92a5429a4da0a749845427a4be4c141529338a84b392c22a8ab8a8471134228843b158550862278453087e389aa0fd41f284200b40189110a843507c8348037209d507e017803500764142a0ec1cd0709) (ReplayFast.packedGroup 6 0x571e2cc869aab8b1fe428255c3870e57060bb95bf8f52200aaded587073d54ae3b3952aab7708cca70410f8222043c13c87df0ee556560a09594ab7305240a58028ab2b0d74aca55b7863e2cf2adac113027156ce33594f6ab6306e41768262ab5f0534a7055ad8e6e1cfc38d55ab847e090aad4c7670db61c6aad3c6ab0e99569636f834d2b4719c43a655a18c56093aacfc7710f6d5676371834eab371b642a6871aa95f0d8ca57559983fe0be4acbc74504c556563688340ab271da42c055918eae563e1c3958d8e02562e43387fcab1309bc19f55878f7e203aac2c6d307d61412ac1c3852b03545c09c557fa87a0be2abec6e50a411e8e41d87a2aaf71eac4495579828a1412abbc4db167955d62e2957380aa0822319c6330cb155c62e28208aadf045409c54af8eae0e1a3cccd371ae61d5c5f081c1070e200c3d4878b0a9631b459e826b1522026403094af017d04ce3cc8132aadb053c28f556b835a0312ab4c6cf0a09559e5f08d3718da2cf4199807b1aaa0c7c077854923e155963fc8890aac7066c098556182b21b9428f555f81de05d2aaec4372ab71d1425e55598f3e2112aabc1c12aab1d841c3555380c22cf2aa8c54f0b01550e3c58802aa57154ca9555418ec60e1aa97c53d1aa954b636c851e90df201443747a583a616023ccc7a50f3154ae0e88580aa2f1e7440154fd84d62a42a74c1430d9e118c28154e38c560942405c7751015533e3678502909b213441984ac9097219c42554c783a2511aa60c05100a606e2a5ac1a110b152ce3188436a95f06540bb54a38c621962a49c0e50cee0a3aa46c011003a0422a43c8670e0951ee2d9947a84c30df413054558ac251521f1c1e107c551a6352952ca8cf0deca74546383c253f2a2cc30f2945513e0189486a83b1354a274b4d83c25502493d21f2a2d227e3ad94b482170c44085489d8b5a51a244dc5b528c522661bc9542912f15aca9748958ac654aa446c413298d222e01994ce910b1b5ca4943a7872a0e9a43fc37729c521de4938b4c90db0dc4a59485f83b25302428c5fb295d211e1c6885e908700eca2c43ef8b6a519a1d7c1d9291909d60ef827483cf07640f3438986e20e22127c377049d08b60ee822c84630774118422f83ba08ba1c7c38f07dd0ea61c683a886eb0e341d742df86ea0b7a0fdc1db03f507f60ed81fc84a30ddc128424d86ee093219ec373067907b60ec81ec84570774115427b83be09ea13bc1df04ed201e1b8941c870b0dc41c2438386e20e0a1c0c371070111a61c8846887570e341d543ad871a0eb2232c39108c911b61c8846c88cf0e4423345018ac61402282c5630a0913fe2b184fe8f5b201c3d64805900e20123f6c8070fd91f6640387d88f3f201c3cf478d900e1e320d0c85103411ea642887a88ff32144421478b90a21e2a3cec8510f391efe3fc87be8f031fe43c047e18ff21f82007c847001d1e1e4238786904b211c412486b90da21aa3eac86d0fa920ae43f882a8fc721fc3f1483390fe20ca433c88d111520f6446883c9053223441447f3911a1fca42ac89710a91dde44b87769077225c41d482f912e20ba3f8c8970fe11f9644b87e4828f219c0a3487190ce21c23fbc8670fed1fbe43387ee903b21dc40e47f590ee1fd23c2c8770f091ece44287b28edb22143b6481f910a207a399c89f0e65216e44c873290b32274399485791361cca42ac8950e65163e42b858e8f6721542c747b190b6163a3d7c8590b1d06863d881a08f5b1ecc0d047a18f5e06823bbc7ad0341051e3d08146801f1ddc00747738ee6003a3b6c76d001d51960ec85ad28c90cfe1b9833e86830dcc1a045078ac6141a281c5630a0512b62b284ac895f1594257446b872211aa2bac5610ae954fe2b5953eaa770734a9d552986f254a21d2c393074904162b581048b0715a42c1550783c6541aa7ac37929e954161cb9504aa9f1d8ca4c54c38bf6530aaa6c5b103dd52561b99494a9170e34a4543a387260e8aa1dc5512875098e1be82628a3315ac28c43a187260e821ffc39507fd0fe61ca83f887ef0e541fb44338ade10ca218c56f086110de2b7843685eb0dec17a42f986f60be217dc37b05f511ce1cb847286a30de41a8434b86f20d2a1a4c3790691082e0f0820a840f0784103420d83c20832a1cc1e328710a260f28288851b0794146447b872e11ea23ac39708e908160f08204897f15b425f44bd8ada12f225dc56d09750bce1bd82f285ef0dec17b429183ca0a42145c1e505150a3e0f2828e847f078c11f43fb872a0fea1fec39507f911e61cb8478896f15b425b44b98ada12e22bfc5690afd14862b585208a3b15ac28e451b8ad6146a28fc56b0a3d50be1ca942e8afb15a42be457b8ad215ea2c0c5690b01515e2b69456a91f0794a47545f86f6517aa22c1e12889552e0228822aa9321343cdc87f0f350f8e10585c507c5551e28681b8a21303ec884839eaa8b164c34c47c990fe1f2241ac85110691f9e43f87e6aa8708cc1a452e3829a06028ead1d525c5550602b80af041154fe0ab810484c31d3413081b8aa7b079436d86d5052102be05980af00510e7e1c5839eaa7715843b18574a43f487c240849b092e4822a9cc3552a6d487e90f848f0916482a90fd21f09464eea96cc6d90aa21c6223bc39708ed4756a9c91d509464b62a9cc48f0916)) (q (ReplayFast.packedGroup 6 0x59ae423806b08961782b34c0312b0d599e1bc837d2ccb1834049823eacc7567c2f0566186f621daaefc2930651508e2c883fa9f2b00444114f859f0a217a7c8c775102d3e3e26a84e715ad3e2e56d8a47099e2b92443c88703d53e1e2b380a5034128ce519830b146d209641287bc9f0b0dec1be8f83904600441024f43abbe508c7138441156d3c461bd837d29c9217e42f8f8b08323c4242fc85f2a963d0a7b0d5bd28b93b8e2dd83a890bf3e0c42f82931dc63d8401d8f950f7a1e4c7c380f69dc7594cb3080e910be3e14094812d1dc63e4468c8f8b091a3e3cb2882c6acc33e0c7ca885f05263d8401d87bd0f263e1c07d4dc986aa0d8c6e44f959ec200ec42f829328ba16dc2d58f8b1f2a592c7718f6110be0a4c1bd962f04360cc47c2565f87aa17bab2ec0431045596e35c849b0d1d59660d481af0301595e33586969f0f3c440b48f869f07032c0648f8f2ca23e0ab2ac3d50741594e1bd8330aca30de41bd964f81ca19dc14856478c02187aa20c04528811f3643286148007000c00282310f9a09eab22ce1b062235fab21c7d90e655906336828a9a570d5469547858f0a1ee25f1c7130d3d2f465e98bd106ae2f8a1bac3bf0b7601341ba4f99807603e4a2881ec9f2f0ed42dd94da9f03036c0834d1987ae0e9262dcd1916660c24696485f86f20decb238f611f023e0c145948f1ade59043368f8f1e86345c62d8f9910be0c7cb214f819ec20decb2296471f0e0dec68b83791a2a06a40d7833706aa3e045e7824103023e5c788954b084a3e2ab25c3d90749591e1bd83292c8d21d634788750f7e5172b23d6472c963e12b26c66b2a09213624f848d109a54eab25d64b060e0c34598564b96160c2462f564986f60ca2b23d6411f060dec7b09645852e590e1948f84ac830de41bd828b1ade19b47a18f9905763d82b1fc37b06fa58f602a8204ac2f1354b0b563b86c221b2b1cc3730da22152b1bd6371a5a0d5c691563786b60d846cf5587ab0e07aab1ac46307d614b49f355a38cea568ab19ca8108aa34cab18c6d10e0158be01d81e6ac5b02640df8176ac571da43d2562983a6160ab13c061190158960d58520ac4701b444381ec9acf0564372851c8eab1d546b35543814e02a4014413faa860e2204bc097027e05dab10c1412c3f1b4419f561d8d620beab0dc1d10afd58660e99446ac2f045435284acac2b09bc33d82ccac2716dc1cf56118fda214ab07d43d005209fc17b560da18e04ac8fa560b88b2110c6115609888e3052afbd5f726d21af4a0d55f78d721afc9b654d389aa138474154d1a9a22e945b884d117295346a6894d31d51135eafb8b8f09ae2dd2affc4cb2bfd581e27284e31609447e0b6816f223d58162eb8ce8899713942655603824612fab00c1c9027157feaff8e3f09ce2db2affc4cd099e2dd2265c4e309962e62afec6a50d8957eea65888d276610949f840df81c6037c0dc55f989ca136c71a55f789c613645b555f58a7e150429c8c32aa431764a9055f3838e0d843ab8315070957c6af88ae5087a2b1aaf8c455088239daaf7c7570d9e14ccac755ed86f205340dc55eb816a52caaf4c14d069d579e29d84db2a115796af28ebb15d2112473d55e5abca117c2258e76abcb2b942238ac6abc718f405b8436abc3011408347f38fe61ff2aa0c1cd2a81577e21e8455089a2ac2aeec14d29e95766336869aa973050c29894b8ab770534add47eb84660d3a354c1190d5206843f582dcabaf1e84aeac79b0261573602581faab6f018c09c55a581da06f40ba55538d9e1c02a7ec79d0fd535ce39f86ad0d6653dc28e4d6f81b20a226b5c1230979359e2ba884b0dfd357e1cb83950a35352e39a87390a3e06b43e34d41aaf605da69bd57b0dfd2cf60a185028f332cf43cc4c6d831250ac0c38d3701892a460e895928f3335bc636879908ae2a440e7843f1a9602b42298d6b0b021ce421b4d37808201bcadc4d298082041a636cc6d167b2cf4a7e4c6d8f322cf45488d6f08a6113c21f8d6b1a82352c2b4952b1ae631b405681cf295a34dc03883571a520de4ad24c6d8f3235bc2298d6b2a5635cc2a78d670d9e184c3a985230e02224c4028d372b6e0e0a59ec79908ae11542288d6f1ad635040e8858309de2cf46af8115038a13043cc952b1ae631b469b9553063e1d5cac0d581071156960a695cd0301559e371823b069d54be1bc95a4a9330104a6080289aab4e6c8fe84a326e52f86a6080728f331e646aa8be11ad6074c2c087672ace35ca5f0cbe12a5e34dc3b194989aab5754aec87991a6e1d84229844f087e35ac6a08d4b03a61d9ca238d55167a13bc6af8115295a2f8469b81c12bae56dcabbc79b0ffe0e22a4ccd5517c234dc0e095770aea214c40294992b6f56dc63655d9abb25752aedc65322f157665f08d37038235cca5787ff0f361d5c1b185230f32114c21f86131ad6352cac7856903a602b436886cf1a52359c1bc81590372355408694ad2baf070402e8c6d167a0c7c0778130abab35bc1358798aba7187432c479995221e6422b8d6f0882352c31884551ad615a43b48d3717c2574c1aa8d290c3a0de436d874d03161c5aae9ca911aaa2f8404c8b3d00f603bc88b4799952234dc5f08d7306c6115c3cc8d6eaba3435c969821124f1573e02095cd81ae041aae5c14f0a9e061aae4c1590699) (q (ReplayFast.packedGroup 6 0x19b47e08f47041e00ec1f6962f0f6a1ef440f87931dea12247fe8fec9deb11a407c84a9025a04a47f48eeb07b613d2772c5930bd920661b18c80810b598404243ed818e0fb2042cf1b10323b947848049007e59440ed8ec31e4e3c5c7778f3d057602144214eef86f20dec33682c10515021632e848f01960e4402481db06de1ed43de87bb103e1e4c438846908d6516c07c868f0d22135435281150d9e14dc0a181bd0ea21b24a0e888100961fe40d0876d010a1412774c48f0cba518240ccee510323c6a6b7c3570d15206601f837b06f235bc15f82932cea164c40c965100923cd47938f3d1e2e122c10781ed0f7a20341cf83b10bd93b9e2458fc49dcb5944024837906f6084c78d803f1dca2064b3a8d6f0cb60a4c15f83af0f7621c47938f3d1e2e122c35d868e9dcb3c2478d8ee5007e012410983af0f7a2034b288f27091a0f0c1cf4ee586f20dec14982bb051619b479e4ed186fa09b2445c7b50f7a1edc3b7877f0ee2217e1e885bb009a59aa423c5bb0c8a0eec2f047ed80d653bc2f047af866e000a399cf132cce3c8a35bc5bb0bc11ad61be94a50c471964136458f86fa529413644218cd653c2024c85f1e2201221f6c0cb06f20decb2882910cda40b2041c08101063e74b338fe085bf20443d740499f0a012414ac2950b5616a47b442959fe216dc7bb40499f0a217c21082951f8e0124b1f900b1fe23bec1db804d007e0dec1be8205040e3ee400d85910b723edc1bc837d047e3e9ca2e8fd70f6a0cdc3e5876f29860eb480f842907f503362c8861e8093217c7c28fc703b2012421082951dd2163c1c5803f108e07b43da87bd0f6e1dbc3ed880d0ee23b941e5888b0946122c7778ef529b6178435a86b70cfe1ecc3118ee705fa0dbc76883ed1e963e8415f85f91f5e3f4439983370fda09ec13b80cd05bd3bd61bd837d0b72081a777c67b1dde16ec800965105913bbe1e594db0bc21aec7e18ee7809a59da772c421052a3f1c423963f0cf60dec7778f9706623dea423c03f071607641bc837b06fa087c10282072c7e3ee4b37801b0b223b9c11f865f1dca51743da876f0f6617ec423458f9f0a217c2c7885f1f0a3bd480381ec9deb1edc3b8885f1f0a3f742dd8ef51dfe178a77cc2cf2cea0b2277ac37b0d760cc47e04ee990be3e1477a8ee88b1f087c2c74ee990be3e147e38421052a3ba477c88630f7e07a2774c37b043a087cb1f83311dd13be67c28fc71df23f742dd85e12cf63bac0189670acf758fc42f567190be3e147e38421052a07a43de877f0f6a1dbc7ee85bb2ce1588e34b90138b32187a803c0310b1d3be642f8f851f8e01242108295007e07b43de87bb101a1fdc1cf8ef920260fb47d0967b1e960b0cb118faf1fa2401c19b85470a8a0daab3dc48d093e400480396798cd63ff277cc5bb1df21782b3bc43f07593be642f8f8508420a547e385bb007e07b43de877f0f6a1dbcb38963f1df159d61bc837b2ce703641484ef99e06588c20a8ef8ace30134035844b075959b608a95fd2cd3512c09a562386f60df438996710d2d3ff638986969f8f0dec43b83311ec90cae2848472809301241bd8b2d06550126210829500923f1c805901306f61e6435d832d1f853f1e8238fc706f62cb41968fc89f8f0dec1948fc69f2f00fc7cb81ec9f8f0ed42dd803f0f3258fc7bd804d043e3ef60f687b50f6e1dbc3b883ad087e17827bdcf030d763ba278fc03b0252086cb1140498cf6108414a90471ef601247fe8fbd2c923f2478f82411f4d3c7e78f8fd69f7b00fc1c5837b043e3ef4b34871311160cb434d8b2d0cd63f1c2428fc49ffb19ec7bd829507da3e84b248fc31fa23c7e1bc837b066e348468a8309165d0fb6b338f1f081a3ff2024c3ed009259b21f6d63f1df501268238049043a58fcb248ee880930ed4b37803f071607643a181af06f60df40f687b50ede1a7c34d87130b26196c2cc866b041a1ecc28e8049003601541d683fd07da3bca823c37b165a0cb47e04fbd8b76087c1df81ed0f6e1dc42f086411f63187c7b1c5990d310a561499047052a3da47d5829d1f990a567d88293208e3d8c14a96491ec93d9e3b687838f06026a14ac2951ecd3ec614996731ef60a7414b8fb09f6b004400e81069f6359247df4f7ba08e3ef47bd8fb71f62087cb1f8ee69f6300fc0f583b50f7a20341cf869b0d3e19ac3898fb1090a3ed2b39c293208e0a9415896491f510cae1958f649f2f1edc3b88f96ac8356f40f64fb986f20dec1be9673040910861bc837b06fa10847dc96412ce7007414896718b26081ab20c37b06fa08127dccfab082e3ee2823c37906f60df414582890b260074106500f86f20dec7fc96411f553dee1bc837b1f5e59048094ef59dea3f7477fc3bf0b1d3bd61da83cb2cd910862108ff1208e109479a44219ef610842c7d63f1dd51086210963f1dfd10862058ef52cce10842fa900e8843102c77a858f0cca108277ad63f1de510861bd837d040a081cb1f801b0b223bd41fe850908423be22c7c40b071659bc0ef858f1026211e1bd837d040a081cb1f8049003616447778ef307f60ed42148846acdf0dec1be85b90b76083402a8eeeacdb58fc777500fac7e3b927bdd00f043e3dea807d66d1fba105c807566dacda3dee7b484171ef559b62dd83bf009a00c40f587b50f7a1edc3b7877f0ee2) (ReplayFast.packedGroup 6 0x1b287ac03f2c8143b63c0881aa16712047435093826a545c1c2507d8d0e3a6a83cc2e1040941de025944e885710ac7e1506d8fb609da834c0412a02041a816c5ab28e1407e2d581eaa01f19941698278a01707343b18389293654ea803c797027140060208fed80aa01da7ebc0d9051d07be2d581ee9fa319b406c82c3051d3f16360887d10ad3f0e02785bf07593ee62738e688ee71dd43b94fb789ce534a7d7c32528393e86049860d07fd3e5e2298b809f1f562c37e4f8b8cda1a727c2c0a52b413d2e3b083829e4f562c37f4f1381b611d2783c60107ed3c0e3b385532c353b8625783bf0d9114a6619852918553b763728159069d33e61b1835d169d31263ab86cf2b1d2d0e2b0853b0d02227c5a186c4913b582cb048c0a90cb1d94a3c4795834655aa255cf8f1f15057e021804502be12ac842468f8e8a1962255c4ab083e420a255c043008a0e84255868f048241b2347c0450086120483e907707aa42042dd865d20d216d40ec802b07221a3c3d987b507de41ca347c043008a00ac1d89069090241f41ea908120ee16ec243907f1dc23b7400980110be217ec83c83fb07fa143c21495e30d1e41cc1f787b50ede0eb4027906b29f60822347c7110caa187a255c65d07420e441208043008a41a42da802b0026004483982b707de1ed43dd87b710e21dc434886e90dee41fc2558601080e41e2255d06d20d216d40ec8ee11dba0ec430f86410caa194c133908120ee16ec3d985e10bf6084c83c906b07fa082428794fa82bf010c015801302be12ac3478795080e424a3cac48f0cba032c30083fd09f611ac4138795211a206615c816928b51bae36c85188d1f00ac0ec82bb0dd61a3c021804520c51a3e0ec802b108616d415d848f0cba032c7d744ab82be032c1d083b1008600ac00a801300220e44230909d03b212ac886868f090643e488188190f6a219412090b290cb43bc432876f0b763c0c78380810eda013c856840721ea0fec1fe84292bc6143c1d484a9041213cc2bb94fa90cb180420390f48d1f010c255910d213a00ac34748198b5651740f582a3055e084c85b90c9215a0b8467c859304151a3e2d580cb21b20ad40b4945328b916e630083fa8957010c0af80cb07420ec4009801107aa440c87784830956101c87a860107f60ff421495e309f631242dc85bf1e95057e1d080430056057c1ea8f85019619742478f2703b21a3c88090ed09562062347c5b50576123c32e80cb2a9a21943da87bd0f76207c3c9887108d211aca2d889d0d221a3c27d815d0dd21354789415f808600ac7cb815f00863c9a0afc48f0cba032c15d85b502be442caa687b50f7a1eec40f879310e211aca2d889d0d2213ec0ae947d2209057e2da82bb091e1974065815f1f42441c7d38faf8f6a1ef43dd881f0f2621c4235945b28fe1a427d3c1d910853e8615d81d902d61baea2d87910f76210a0b1c60d07f9057e2da82bb091e1974065954d10ca1fd43de87bb08d211ac3c98871022a516cb2d889d0d221a3c0b1815f0dd61aec09c87971076104c2824f9780863e1620f910e908f16944238f7bab3e07aa7a5c2092159034636c874c80ff0e44068807f0ed93ce62aa814f0ab93cc60a785209e4f107c84d4f238dd205742ad4f138ab643f2774c5bb077e01341d6487385723ba40b488730f26516a784c5bd2b99360e2dd83bf0bc533e614982af051a0b848644c4987523e4423347f583b21fd2432d4bf2a99206623487f5904a210a3e1c6b32c051d0ea2e836b0fea1ee2399c0370062416a378c23902aa0d220a3c0d3053a09ec0a3945c8007000c2c481e90f6a1f2c3ed86f0800709dc00187df0f76079a14bc03b066e032411887cf0f961f7c3da827b0b1251720b2c2c32bb1002e78a800b05260a5c0b2400b80163c62139c7c30f6d002e3d8803f0b6e51743da87cb0fb6206478996670e661f040248743035e3c5c169820f001609e432d86651e4e5414139851e8017078c024800b01a607ec79385b9072e19ac2d1840b0c063ce240cc049066e1bc41698f170f630b14b2446f184ee09d42c6800d04611bb62748c488cc716dc01f945c85b31d741c2822d9e221b120a3c7db0f6903ee0e095c2810f3c647868085035206bc78d8f151e12060401f85b7053a0324a2e87b50f7a1eec3dc87bf0fb61e4c3fb8865045a0b1c16680fb04f6196c0438f391ffa1a5c79886e902da0daa043c7db0f963b0c043840b0e6503ee06483370e66051c07d848d093e3c9c798866b04e73ff42058f38828f0cdc3998f1301920e2c1bd837d02da0d741aa8f3108163ce43898d8319f209cc02481db06f20df40a3422d80920fb41698165ac923c5a0a3c1f903ee1ec43b685f100fa08fa043c7f705fa0324024836f066e17d40b2827b04ea08b411886f10dda198416c81f30492091c0438859103206840de81468c2b04ac0364165819201241b783370bea08b4118827b06d20dac13a86150492091c04386610cc61d840b282d92969051e19b87f706ce071c3ab838910061fec0d08855019e021c367814690330a4c1bc881901ed3c46402888297cb2f940f98bae9dff1d7477dc6c5110620141c44ef58eba0e225e7c5990d2d0fb61bc837b1a2a345c1aa8bce852b0d746d140859e1a59441378049010a162414a85b70b6a16c47f2900f1ff23fd414982c10586)))) (q (q (ReplayFast.packedGroup 6 0x13a40e3875d06c621b4ac187ff106621f4770485b8ace5614369885aad8706f4b618384aea703bc0e383630a9221b4b61c7ff10061e6c3d496c2aea3044c3539708ae9f0c543cc574d82823e1a0b8c175083a05c2ba5c46f2875572614195c8ae8f0bdc17a811f04110a163a08745050a5d1c17d422d864657cc341822caaf71524abd57498b3618faaa4d5490ae95d1e0d58350ae8b03bcb845743829a5d0613e834cae7f07840f282f4ad875b0c09a573dac721b441ae973b91121bfa42dc83d10b55ce62e085e8ae6f1d2c3a4817d01fe550c0dc57358b82179ab99c031290640b2a69c63929a55cc607784a4ae5f0a0c1a6572d8ea21a04362572582465c943e15225a44a11fc908572b8e961d2406b8102ae530c54849544ba896237a849c1c721255c9e07986872e115c9633b82faa12703b41af9092ab8357041c25723872e12dab90c1e5072e19dc2d1571f85020bdab49c30b2d254a3615c929e8e474a341db92868d9719ac34d46c78d961c8c363571d86ae1b44b8dc6810dfd5bae25e96eb096d5c66a788520ae2f395471b86871a855c5629081ab097d55ee37f957b02e95c4e34487989cbf10ec72f4c7790fa57f436286a718ed5c46341868118c95c3e0918896a90f1d44af983610d06521ab05d60b27aa0eec9d6570d837a5072b85c0ef02f155b62a8956cadbb5b743625709acd21b12b83c4ef0b055c1613e945eae07048c17d5701823212b2b7ed7012dfa2f7ab80c0ed01de354ab7fc0ef0d0259b2b7ec0f3185d5bee026837521db43b403556f984fa0b32b7bc58103461472b7ac46309595bceb798e5109be3a62b79c4e909c238cab50d6a11c9613a475d4d9b86460c246cd56f1839e580ab77d4750271150e2a18363100d5bb62778d6aadd7047423c56e984fa53d2b73c27d29ea5b960d582faadc7044c16e56e18a3e14640a994f0adbf39ec21e8eba895f1a9425756dd90ce21eaa6ac54d0a3d50a6a6a9428a4fb0f2c1df927ca9df0134a7786b6adb711146f956d98d4e0c4436456d781c206e2b6ad5170261521ea4387fcada7512c09c542da85a45a48ad840b22bd1be637c86f526cd5b460ac815108f15b3e018902d077e0134a4156cd8272512c36247cd82460be23dcc7cd0f715b2e0d284bcad930694a2356c789d2042ab62c1c102f70d8c436417982f206340bd418f807607aa09dc79b022604c209bc13b031e04dab61c19302e9346e75d8ba7099e3ab2182c3050f32346c1888b3a860b5b0c18e830516955b0e6cd8303174d5b0653c8a6f2d7f111c53b56bd96ca0c7470d56bb864a2d92b5cc05904155ade58f8c9f061231f2b5ac4d109ba2e1aac1c1c72b055ace02984bead632c7c67284d519a159feb3f9289083244e2b51d6a3174e3a6426d8ebaad5f385421e8df4ad5b05641a856ab9bea110c70a569980b25a62571cac5087a2b8ab54c1c72d4f0e1478886c8ad4b1a1c07984e1245d5a8eb518ba309b22e32b51c4e709c23a4a83ec68320f921ce3538872a85343fca1490e0a1df43bc88683b521cd5a8627284e71ca1135eafc84d6ad3f483cb0d9236ad3b004c00d8076ad37015402982fa8f8b1f14408948aad330b9c105556f89aa55baa4dc0d90519201ea9d949b100d53bea77806aad2f0504a2a56958d76504ab49c6a70d915a4615f8180ad1f05341a6568d8d060c5c99c568b84be18fab44d27f082644bab3fc417083e44baa3dc1cf030151c6064947087170e2ca3d4069806201a2a3ec75728f9051e3328146852f0a7c14b484d89862132b36c4d52cd91aa62b286a896871aacb3f400b810a002a439c751168516b62d688729e3f0abc78f5469899a51a2a31d63f28c55a0e24b9682aad71704b204fc9878a3f22a92d5252ad5440e2d59102ad0f00dc0f5485180762142432c37910c9206601a88189f0f0ddc7c355f989ce57e2ac2c1452b0953a629894e8913f158444f4f0984323c22399c03f0e6558861ae9620aaa30744aa854af838252baae5c1d12b95201e3b18806ad0b02b4a59543b8ad650ea4d0d6852d0e26841aa891ead0f0d5c1b188faad0b262c4e0835d11f95a0e2d983c9073d5a0628483fcacff16842cf967da87e12f2636c1cf18d935ae3598d6aacf717042e1874cacef19b4160869a968713645a142dd8d4e0b72b38c2331db959be2a78a90acd7053c28e565b83a215f2b24d649078a0ef49d45649a1d20ecc87056418bfa168ab17c44d08a2113c571561b893a128c91850eba1d6586c7e483bb21c5586eb0d90eb878a43aab0dcfc921b5582e1d983c327c543ae1e883bd27553f261e183b321d5221e0248213041e3f22034c211110e01a2005c00b1e355826ad1828eac0715bc05681b891bf071c09a48dd91ba237c2d155c58382072c0e38a2cab8707340e38ba4ab4315842b28ea8ab1f563cad08d3101da2d7aad0c0f501de2cc2ac7caf517a603cc5fe558786a60d545ee556ba86a2e94a1a84c91d51536e30680930aa20ff2a69c6350b4552fe2c081a3034e147c3a087c6a96319b434b547f812214441fe547d8a661b3caa995ef11220634ae2547986160c245d254718cbe09e2294c52918595186ac3839ea89f20bc43c4851855e07b2421ce5d1d261124568442d885a21620ecc1d9108652c4428510f887e32ea816c0312059440e10f81ec81f300ec07c50f9910e) (ReplayFast.packedGroup 6 0xb24c18c2fb066160be01281e5305b040c166582b995e10fc65258298e961d24b9582cd059e5b5c198827d05c65fe2c13d0c124ca0844960579d86aa5e72c12d4211b69608e64e8bbd06aa322a4e4d821138e114c4e45539926224dc49e84d92a716086226844f143154e64988937125223b4a9c8924b03f113c21d8cbcb03b4b049ae82192181606e6578ca5088e32b2a90c43d1c511396a9084e309ca2c82a90cb1d09d233824e6ccaf08a632b2496c92d139a2724a9089c4b03332c465384d919594c0690783c5210142be98090af078642c2980c3d12601605ec0b90d50786432ac0bc3d1078a4dda4f2d52513c9605602589f4a90716942d793c693eb00c4a4181ec93cb27d44f684cd13c95f5e0f297d6b02719dc07257f18b6207b226fc5af2951131626284deac235fc4b0858118e821ce4c038716b0171d0439c871ab00f1a54a6957e9b00e114c2278de4af4b113c21d8c22af3b050407d579181fa5cda5e4cc050eb22f229a8d169080e4d42bc3c3c307764ceab55c3112ea15846bce9786aa8f1d2c3a481232a8e1f0aa8ec75d2fd20e22600cdf51c225474b5583eb24312f26310961117922fa460097a517fd5e2e06f8474ad6b16c483b4aff95f22bfcbc58afc9883308c620978b1871137e26f96b51c6a132471f575da842392ab6dc1c711c1261646a8984a4434884245920cad572d94bc88c04abf357e46f2980b1bcd57e6b5584592db52dc63a087452eb9135e26b95f916e22e2c26e8ba4aeb71d841c448d591aa0c8cbad580f81b2040ac06c5c70b454c061e29300b017111c6ee5809abf2135c5b1561191fa534c5fd4d7faf4e35fcbc98e152dc658442ba58079bce113470a58058e32600e1628188b00321ac32457ff8ec21922bfece87099e2e3aaaac7610c9221bcaaa57fb802e00940f297d8a8f31d7435394791df55deebbd8b8aaff3056c0dc57f7834a06cc06257f59826139c57b57f3afe610542019370afe74e142009374afe35e740e381c116015fbebf7835706c62fc2bf7cdd506aa312aa7ed4fd02615f960e381c11609310e14882cc97eb30945fa958518855efe22996de9bb71304bf24985930a23a2628cc5106ae0d8c5fa4c5198a20d546ed55fb95322abaa65c74b0e92181c11f97bf011606e23aac68109b214ec3aa488da99657ec446842708464edabf6c75706ae5614ab29630afd71314a1457e99e221b1ab69caaf06ca2a020fdc04f03f557f608a96d32bf9557e2a4955ea12713548494a99949e29441ae8a98afcf184cb1857cb8d2a0b32604c35906b630223f4c75d2f951f563ea87e8afcb59f4a684e918a9614d42a38e90afc714b442d4a4f86ae0d8c52757e1888239d2befcf112bf95f760e381bd14a15f6e2fe861ea60b479498282a324bd5f6608182c6afaf5b5c01440e581ca11e2beac54d0e295dd6bba97d5155a0c7451b57d5862a0c5c52357758f322a041918a30952f1d043a2827d2eea0d3254ad6cb288d28ce54b8a3306460c4454a4a97955a291c1848a96afa75f4c1b0836314995f4e531835f15255f460d18580a867181ca1957cf8e821ce438b55f989ae57e427484e11c615f3607e8180ae2b1d043a2971491ab5d6c18588d4af971d4470c57c9a6964d741da9340930b26fc1848984af8f0d646cf57c584fa1bc2b48c14d2d220d32be1c69505020b22b6bc74b0e920374b6b57c184720252bdfc08f2f2d5ef601f803b24155eee2cb859d0c7d5ee63ae8384af6f300c6d3835d1c315ed606d8102af6745d49c1840d26e55ec61ab8bea9a37346cbd997b117455ece27384d51d4d5ec62668b96af5f103490857ad8cda0a32bd5c3952e925ea60568432af075e0c69a8da906b23012bd3c75b0eba3852bd2c3772f155e8e21f8c20ad4f1d74b5357a18152016ab22c04d290b00c4a424b4b96960c2c5b24d9b9b365912b54c75d2d515e7e018948303cd083602c820ca1d35e7c1e883bb21d15e7e87f83bd27b55e760e681c303922bd2bcdd79b078e0f4c865579ba6ee0f2486a5799a72e4dcc1e590d0ad6b138426a8e2c89bf2dac5b684c716e9131626284d309d2137c74344c5ad6a2e3c2628b98af2f181c11f57959ad65342b5ed6bd1a695e4e70a81c916c95e460778e00af1f0a7c984578d9c3a30141ae8da8abff4ce48f282a726095346aff94d0acfb5c8cb3e578b8d4a216abc4c9a5087626a25fbc35306be0d845fb578796c606f46015093822a424abc2c75d0ec23942b57d6af08a610fc6f9568d86c25a32bc1d78317be0d54693578386be0d4c5f957498b2a5d22106c74b0e821d2439c820caf0318141fd577f88aa10f4537577d8022004c05c420da9f60832bbdc4cd170d5de658080f516715dde13e94f52eeb06ac17b55f9abf23a5426f8e4caee726e421e89a8aee3048cb9082faaedf0f2c830576d8042040abb5cded0876377abb4c32309ce15044034ee186463b82bb3c32309c25d4abb2c83510055c9e08a86a509c20c74b935669acd21b22bb1c4d116315d865d680ef18c95d7e34f9412ad1f0a0cb47575d8d2a19e2badc8d7062225c2bacc1230f8618dc31d8745072e5c84a6c81e105f55d5e2378678ae7b07041b1886d1e225cb2b1dc7510d025cf2a6ec5930b3218fa116c1c70eba1384b1d854506c208b43fe872710ce5372baac0ed06be5b0a770c1150d4a)) (q (ReplayFast.packedGroup 6 0x19ec13790a70d522c4464f8ca11932325c07781bd0eb259b2354c371038231dc63f8cd319b6050c3544c778eba0e2463b87fe8c0f27243038bc98e725862303c6071392074c1328c890e821ce43a297f70f2a02ac06280a9308a2f24b9a83a121d661d4120834f307e32146d783551bce10fc6ee4daf9b5e10fc6da4c85981610fc60a4bc99392074c13280c501526114bfb87410e721d145e498748c0f272439c96191392099464497bb29ba1d0439c8c850e2e090c303950a9913074ca564c8597922fd61d0973521d660aa5e4c5fd0c220bf44e481d304ca1ce431087452f5613bcb9c83312fee1e542c080ab295a612c87396e905f6148c2a694dd2a9611dc1fb8171307e2bfc6008b551792176421f8df6979360fca91985f02d2472410891d896ab2f246034aff95fe07041aa8bf516aa37346de8dc51b9e310607783eb08c648625fad86b0bb210fc6df4aff86e22bfc5f98c4d0eba310257fc3710ec22fd4bf281c715fe2bca5fad75b30d6200c2ec87f917e905c60b88c9f087e32520b8d0a7038205c41c0975b307105c685381c11912200c3d487f9190a10fc58f8cc9307203bc0b84c89828605046444c85996a32e46428895196d429e5df843f17692d4e8539857043e084497849c9aa721d0439c8b5313921c5cb9a869509f2135cb45971ea8671d0439c87170d2a0994c22987b00b250cab8fd7f704ca5eaca19887730f66072b45c7410e72272438b86950486078c30382652a171d14bfb97ab2d1527265a995392e6a27243a297f704ca5eac84381e10b8e61ecb8f964093931d145a985fd2fee0994bd589c92a161a54b45d80d3061542e5a987452e6a02ac19889c904ca5eac1d084d70bfa54e43a087390e32148cc3e97e92a165a2ac3ec7410e8a6234c3f568ba1d65d725a9d73907ca2d4c3a087390e2e5ce434a95392fee0994bd5968b2866421cc3dc5c7040d51e675d94791b3150ce3a587490e721d14b9f82f929a6171ca198242ad171d0439c87170d2a1d14b98824303c2181ca69968aaa17402ca8482fd10ee0c7c19097772a162c125aacb0306aa2d52c35d86b2eb5610e96690d1042249caaa3d2bb2172084492f4b53ae7254e413297ab16a6421c0f085c72c825f0c1034b53ae722d4c1f240e586621d14c40988509e6551c0725731858262025a9c4c1066254e42fe97390482624c17e82652f561d0439c87452fee02acc259611307e61fc17d90e705825abc1cc87190a46402cc42846116a620b4402975b07125e9cb6f4b53ae62610c1aa8dc3094a03bc5a957319cb63084b988b7eaa7361eca9c987d09f2135cc475895992632c41918b12b11f5ce413282430c0e078c14980bb0e8a5fdcbd598112d160be4c47587baa72090c0f187410e72181c13297ab30225a2cb9c871b30fa1d1429197f707ca0be4260887730f5623e43b9894aa7354e4c475895a6ba49948609877269554e6c3e87412fee1e5413280ab2f5609041a797390e961d043a487390e8a625434a953907c25904411954b29f6005416382f905216256167954b07c1624e13e9528b123113c66f587db0fa623eb9a83a121d62732c46d84505c2534cbd4801b2d0219e2c3ed7390e821ce4c3e871704860b040f1860704ca5eacc08968b07ca622e3a29880b113402c2298c9eb10f549458b8ccb09ce331ac42c33131071f0c279588186625c0c279587d84ca5eac2fe97f7309661fcc3e83e4b0ff5fdc3a2863906620bec14081e50b4561f63a2987d30630b04c18587d89820bf43a087390e32148cc3dd86f2d5e402c887584bb0963e54c225879b072327ab45c5c72d1561de2d583bf009a27d2c3ac3310e2e61ce16082fab0e303bcb6150aba15649acc38909aa15761ccc38820f215561ce8638211258961c610d821524994bbe87f90a50426425294ed10125de084494e586f997a10f466f586d880a107c20b917cb00b107c2029190af3710fc73b5689ad124bcc953821122155a26b44909b042642aab44c21f2d115e463a08739300902ae0e797f70f2a0314a56947b030e02acba497bb2f215e66bcd9798b0d721bcbff586999ca327c1918b1eb0cf019c09c43b787960edc9f158658bba176c74c582f802e60bac31d26f081a49c2c30d53f0b71429e853909704264412c2fd13704224522c2ec21b04224b1ac2dc215249d414e829821320c9616689b82192251615e9508219249156f633185b7007e56f2925d24b066161562d992a8b097171c2f483e0ad13493410c92a69273479c8fb848b23d924aec259689251123be4778939039a24aac29c2cf301e0b22c28c2cf24970b84166508b8b56506a843d24b213e426484382172115427e84f821d041e42a284fd09f2189492ec288221042a086c9255851b09e48f410c9268b09f087c10892c2b09b100420b90f28b5f16bc2d492a6b097100420b9290b09316ac2d885b727a5611e20092e6b08b171c1045843887e311a87dc5c704b6082284fc213213d439ea6e97bb2ad60f8286fd0df094612349ac50dfa692123c99f507ba1be41d483d848b2109437e86f84a3091a43ea86fd0e7091e437ac20c48d252d605610898148d231974348583fb07e43548468213214160fec1f9277043248fac1fc211043e4b42c1ed281237e123c945583b8bb25472c1ccc8d06aa2efac1bc4c71c7560d62d59076b067) (q (ReplayFast.packedGroup 6 0xd746fc55259762328c1ae8c80989f0d5c62754fdafde5eda12fc25f1b9d535625195bca69b5e1c9a283b3269916b601a85aca8d31494a345433847250ca2d7c5b70b5d137e30884de8fd31d6c3f45479838a5f72a36c7592f4d4fae36c94d4a76f0c44b7153578d665c928cbc6e52b91440e01996829ec300c48814dbd8dbe5a3a54bc6d92ad91f3635987cc821f0df4ad840e58226043a054c0e51ec236f405483a52d3a09941219797152e376e43b8d109b7b02a40728f6126ae465c30e83a50e725864708969d0e8a09946e797ab1b7a0b3c020946710ee376c9f54dbd874a384434a94d309ae439c9f58dbd30354d5e2e085eca32f02a47b08fb71c225a743a087390e8a465c38b871b0d2a346427c854d09ea11e4b59807700326044bc0892ca32f3d8407280a90e724d5c27c44c3a32e4edc72684c31c7d4faea369340a6af1e94a95871325b20b24020980ea5b31c4c1674f61815201c44118ba49b7b36f410e8217248d36f694d820f25d936a618f8321171d366620f840522bd2e96323826b2e720f72323c647015203943a283d71b3221dcbbb8243174a24b26ccc0a907ae191c0728d119a22105c6bfc41f22b534469a3841922d115d63ad8574974b0994b324647815201c430e97391046191c1ee4749a78a469420693ea8c8f1d14054864700de1ce438987a50e92039427987cd0d2a18742fe80710182030c13282412f562e94163972b18da061cbdd942f2f512e963a096d72fae50cc14846478c3a0394b9c82cf2a960f743a082410c3a0994bd580a901860304038806f01ca0b24beb94330e721c64167954b01d25b5c13781e521f6148cb9c83b100ba0a4c3a284c10206154c96c817d2e6e13cc04a810d09661f341f488771b7a2e943238da91afe402c68881c71745344680594791d263664688848b03e64af25d2d36b24d24d5c9a285b509163d82323c5d90c8e53f4ae18ba4a9fb114c70b4ba5a0160e24b6a8ba49b7b21dc6de9889163a31ec16e8c9d038e53f26bfce1b1afe2d92963d2c7042649b2072c26b01c93ede00a801d00ed2726a9289c92ffa3a524e4cfb72ef503963a0873901ca1c5c16089c901521d14b4e83312d3643ecb73826528c75e5c12153b7a32e1364c1b51979c6238d42668e2c939303944e4863d2f5660445e4c1e304852726054807113925ce4b2047c988a610fc4eb422384461f243ff49c9815201bc072980b0e821ce43a283d70e2e43ecb98854d139224b6c36892c96e3280c506846313e5272630283f6925b24b42038419276d24b68c38401232d1d263a087490e722724a3140e581ca5e442a88bc92d1602a42fe969d07fa5ea2072c0a9179218f46e7873901ca586431c968b0e8a17f449683312ab25342496c92d01522f24072968b0bfa5a74198863d0e7258643a097ab2f526084a69869516e25a0438c492dad162f2431e80a901ca02b41d297350bfa5a7419880c32f565ea49bf892d0e265a04c17970c925b1d0439c892caab35dc4a2b4bc9ad16039417e95591e065e4429184d721ce2f22aacc0e50e725864aac80e52d165e54198555981ca1ce4aac961921cd0d0e047834301c2056aaacc0e50e725864054968b01ca5cd419889cd04ca09046e79893259a5fa457f83553049384600b801f00ed24b638c892d300d374e2ec986a9b5336a48058dd31d662e8c0a285012ab2237a6d4d7931c2236a45b28139028a5564280571f838e61aab86d4d316e30a045b8568bae7202a407280712c83208c1ee5539924e487c24c847f244d4b369cb92cd042649ca072c73901ca54e4389953f8f4a13e2a9cc0e52a721d0439c87190a9a154c0e982652a7d31fe63f91d4aa7f02a46e7969d0e961d243a284f50662048cb73983304fe0304bfc553981ca13e29bfc0412e55443e1d983c326fd439e227844d087639d26e7c055308932163a08745097e06ac28e4c018a6a15047454b558122145628a815a95ff5e946424171891e45fa072c2fd01520ec41eb83db00e203940e9873909de54ac2c0854d0e2601bc87d874506625b9c132852305261d2c0b880ad08665cacc148091059a0b8cb014171af5617f4308805d0c4253741fb847301825cac87381711b9e53e457f8c0116aa2d7c6fd87590bb25c32678ccf119ea0d545e64dcf9b9e3732873d1d502e231fe63f90e72a16084c8875523880244caa85d405091a48da072c0a900de1d1407283312e6227264e4984481cb02a406180c100e201bc3a0873904ca1c64bd5984531160afcbeb951501ca10cc1f9855681cb1d040548265018601bc06087390e326114a6e80e49b9f373c2d98f6130c644b27b0c03f1ec150ce0aa834ea1cf122c25190e70426488a63fd1d5307a31fc109953127a94866873910fb0824732873c48b0946470a6e7d3a525aa084c93d4dcda59249bc10993769b7b33848058ca098ff46fc8e98213241d31de8a1912f042646125fad86f08a6443a5e4d7e920165d724e4c6952eb213ca354c3c1079e42ea272c4e5303102a613580a88c0f0c845d240a9939202a45e440abadc216e401094f12a7d02a605486a90c0e27241328c892e6a5374bdd97490156421a354c0a9139232245fa40ab8b8e5904a1940a98982181c4e481d304ca322439c874509de5ce4bfb8581015603142a6809d0152611417c83e110ee552c16782c7210e) (ReplayFast.packedGroup 6 0x1a1600b802502050e9e009976c8217142408583a7021601b41ba850913ea22842878ee3072a1a147ac4f6db042271a7accecf06ea3fcc2af8f1d083e3fdc30f87112e912286aa596552052123c7ac468587620dd403685670ac615947f98fe71fbe0f6c32e8eed009a0eac40b877508da034c7d681e51b1e12fc0d99739086d0e9e771839506ea159c2b083fb13ae39d4009942108ae0e9c5618ff307b6363c33fd7f7097d042e4fa850f1dc613041ba806d09f23db41d885110a1e14241ca87250aca15843e195e3296606cc25f86ab0d5e541c2d1801703ae079450e88a111c225544be83a706a21a1433f810b1f3e3f7c4cc81f9291608a416f4f6d86ea0fec00983a71fe63b3c1ca85670abe15844eb8f1d1b1e3dba4fac5091eda27d27b7c41f0ca23fda6c7c5c30d56168a4fac5670ac2396c260837500da06440ce87251d2a13e41d88b8b0f86578c6c78d0702165b6418881f303ee220443c879d0fca04d409c82dd054e3dbcb2a8f791e6e16d405e89f49edf15947f38fdf08ca3e44a454f6d8a1e0dd42af84ef0aee0e847f98ecf2cf617b2771c6011dc60dd482496551e9b3fdc20c8f3a9dc70dd42769655083e3cda430ce710d0239ca276c41709d9204620b8ff28bbf106c20f8f3286eb177c1ba841710220eec1e88fdf1a323bc2408c3750bbe01b420b841f1e3a552c68c8f4c8bbf01b41ba84170c8a169c2e68f6f080a3dd42dd8ee3102221842ef86b91ed93dd67ef8fff074e0e8402183e49edf0eec1e690049edb107c79644eb8ac61594740437586ea597427548218bfe180428c44ebb0c60dd441084ea9dbf3bdc24d8ede9ed73d5c24d90329e83124c2508f549e1f18042d14821904217341f283a0904301b441088232a9634640158f4d1e82123c2508f0e9e9b3df47854f0f9046004caa58f0f00d93d062b28edf1e823d3410f80bd2df53c3e7b68f0f080e3b8c40d87bf1f4e3d5c7a890151e9d20860368f6b1046004c0158045008620842328f6d1dc6206c3c087bf1e1e3e9c7858edf017a0134a394f0f9e1e3dc47ba8407202a3dba7b6d0091e42400c20390151ffd208641388210f7e204c7718ef11e9a3fec7b64f6b904601b402280431ed610747becf0f1db63fec3da876f1dc63c827b5c41d1e1520e620e8f3a89d70dd4c31806d0aca1584aa58f5b1ebe40e435c849b09d620e43b78ee320213d7e1d08d191efa413479d80bd1e010dd67b5841930c63dac79d806d08321054200987f0c02169c79983751e52202c01f8f0e86eb1734284968100260084046809106ea3cb424b8f5e86eb3b0c2af8f5f08ea128c25983751e1561fe20c8f249ed7618c78e806d1fbe3b8c40d87bf1ed63f3cc3ec03707dd0e3e2b38563011217ec1c758758ece5862c37c6310869618e1d883c307760e847ef58298ece15eac0cc01d020541362b283d71e024044018821f2df5412e277965aa08b0afc03d48758d7a21d281fc01300e540be20d8ff6a047105c8214ffb85763d827bfc65f054a09da7afc5630aca15847178e811d1613bc1ee4f3f89161192405c48b073e202c232c5630aca19742324f0588323cda276c41f1e39119e7db810286eb06e40bf97b480db0dd41d8806d07423fea1bac37500da3fea1bad8291ebe0dd4b258f051e7e408c817965508ce40fa1bac3a12cba3c1482598291ebe41148178467207e0dd4c0c8f7e88cf15942b0812b090613b4233881f1071411679f9023883e101c20e904d20464114300968130af004c41150158c025a02771c5670aca3b8a428c21d10a1119e2b185650196119a1bac56507ae3c141ba9014b097036c01458418ede0dd2c1cc3232e1160de3b4857ab0671da4a51582980da552c7fd406d88323cfa034c211006207ac3de877f009601b422e806884f3199413c5825805a01aac0cc81b301b1efc816506d841e0b4c0f380030f6a163483658078c32168a7d7c1c500c23eba0b1c09302c55ff63b4863124fb1604847c1a7086d1c8e847927d0e45299653280631615424659980611505423e84c908f076a4242bfcc06700ca28c2bf7c5910bd95c5eb8b97131a761a0c71a48758b6a21d2b89c6812e255fa6339866f0e995f96355874d0ce612fa94ac48b25295f7e33486670e995f760e5875d2fbe0e22bebc6cf0a5e1beabddc0fd01fe02babdbceab06ae372aa71c0a529c551d607784c9026a51d42565517863e545abd5c61b0b455e9e9a9936109164d02bd2c6a509aa1b22bc9c4bd2c0306cc21b551780c25804a8b954eaf230454352875d07121ffc3cd883310fa237cb0b848f0d8912be08a84d5095d56de0e295b6af0f545cbad44fd8c560ddc2b187ff10061fec4198f8710aa13f4256577b80460ff2bbbcf1708323f02bb8c37b066221dc4438f6487ff18041ff570dae1a329aba4d67b0bcd590eb1b9642ae6f175c635573183c2098aacbd59705f55cae0e58386ac8737ac1a98db8a8a3159c1bb862b2c86094207bc03b03da514407b53bfa79a12249df550baa164f52b92ce211566112c719407580ea014421b570d9996175c66456e3834e06b4a3d97cd01fe550ab6ac60907ed5b1e2ee96c6ad671d0439a8658ad1f1794a50568baa56114c56f568386660bdaae4c5910bd1570ea1497c928ce21daad8c357175d3ce679c947b0ab955b66418bb306aa324a6d0cbfb1b42))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4c24b8f8c8217159c2b185611cda159474f8631296610c40d9808d07fa3ad425e86090c021a0439b87171d6d00062b385630ac20004085839b1cda10c4bd4863115be115c7594d4b9a963f9c2518f509a97122c6a54f71886210cc3a28f49836612fa1cdc00107363d2421884330e823d660d685209e930e6c000843100020e6cbd48397021615843188f1d08de3cdea698a1908ae230278ec5650ac23a9c2b285612f5238fe22b8ad69c731b642904d4b891e3d221cdcd4b021601b42b385610736228673c86811ced20460ac957c8737352c000837500da0e6c4508e228737159c2b0810b0002352c36c85651cca12c4237839b1022388e7928f1c8737159c2b089d913ae157c71383a121ce0e6c3b28c731d9e1d326b1c5630ac23a2a6a5c0010216352c2b385630ac2396c4f68e8b13de10c4b8a846f29a5352e08584eb8aca1584741410b9eb213041ba806d0ac615940858ea309d62e4c3408ea52a5630d407786470646381a019c5670aca00ca1d4c7671ee1042e0858001075220446a58fe3082a40726a5c40108063fba408c00106ea0f546a543a99eb200041ba806d0752153479288112caa352e79b8407204120460008fe3080a10c47fb86312fb50e7e56584571d09042e7ac80010ace159408585771a9615341d08d631cae0e7c40884349ac7388c03686811ac5388e2b385651cd238fc4088451086a2b6a6b1c06d0ace15947208e6b08a2204421a86509a97158c2b28e390aca158c2b38e63089e1144750986f15a9042e7ac810b0002358c6a594be9ac73d642b385651ac6388a430c5670ac621827acc4ef07423d627b8c54d2fa24faa7acc0011e4a3d627b7c4051fed3c9620c84011e493d660008f1d9fc6101c78e4f3fae2a10c236ec6dd0dc2168a408c3750abe1d043a586312fb65d2440890489e4318c43e34f058c26410a000cf0506ea3cdc00083751e0a10748204f059e0a105420e8f209e5316d424386f7056e1a42790d6551e393c16b2a80011fde10647994efd88ae3a9a760c6d90e313aa62b28647064a0c8c64c4d638aca15842b38e65089e1144733962b1581207e1918646902f0c9465d480b894612847f74775affa17ba323c72f0322067439296688b0b40341d98ff288cb019c2324133815a10da085c5650ac6381c260837500da3a8c74085630ac2159474f872f033a1c943408ea52a562e4c61a80ef0646512c364400182160dd4036864707520004b428133098215945658e87198616145c3413387525a1428785650ac204cc75486812a263aaa099c523098215942a6854f0ca204cc3408cd5173616160308465864a207a099c199032206742b28c3b1732334c077809902e6018409943a98ace15942b08e650a9a00ce72b8e690d0239aa000cd6300da0dd432385091d8259540008f291fcd000603683751ac6191c2848ec107b6595428783b10216157c0198001102e1dd4232848b1d9e17a4b3d857709e500ce7ef80331de100062b3856507520eac2c28001009a202c7764ec18762159c2b2900d20523bf41eb8ff30b66122c405846500023b0277ed029201a0ec42b3856507c23bf4450804d08ca3b067c883aa806700cc2d9880a8c8f358c085806d0ace158c2b28e6309d63a8c34086871d4a35647608ea108ae2b540568647086d3b0608585650ac601b42758ea30d023b047524ee3a942544a760c5650ac6159c73194b3011a0ff430495129ac7042c2b385630aca38b46b18e631c72113c2288ea12d0a2b52716c5670aca15847328e3b089e1144753968515ad358e2888509021601b42b3855f0aca15e41d08d631cae388c1cd8ecf1fbe3f9c1de848f1dda3d24a6094ea9ac7042c28483a100da15342b283f11ac618c430f8ec11c5a113c7424ec189da3fdc245902a9ac7159421b80ad073e19442288e410d0238fa328cadd0d022b6a1cfce2d08a22b2a085c37500da3b8c085839f07ee0ff4009808d0ca21f747f98ecf086e157c39c87410c625d22328c5630ac213bca598e8b0aae155475a84371d661a1c22b968b0152358a1cfc10b1dc619441cf89f581220ff240fc72f03220674392944c90131d1425f46518216159c2b185610af239b40d384370c623acc2aa855708ae073cb45439f82163b8c1fb839f036e1d2c21b439f873e12cc771855f03720234b40439f821601b42b185611e52122c74584ef083238bc1d98f2082173b8c1ba85090a1e144408589f507e6194427785790aee153c1cf8f04896b0f1477e439f872a01b42af839f0d0a363c25a802b00822024ba486310e9920262d98ed31d820f1440544b58d0a363ca1f84be873f01b42d98399072a157c20c88091eb2128c01e839f08a2021cba486310e9a12d46c7960311712026404881f1ede3cfc7a84f6f901e1efc404881f094611947d38f709eb31064785465180da042c284865109163ca620c8f288ca301b41ba810b0a12106476186512052119441387bf1ef23f6415b86629e773b1c7648dc3066e3b32328c3951dc6042c20c84170a1e3cec2b089ed1b1e157c328861f0e2259ec2f449f580da0dd4771810b0a1e14241ca85670abe15841fd8023082e106479d8f371d863ca46c7848b0ca2187c2a68e5a8217143c2848ee3072a0dd4036855f13ea22847f98ecf1fce123c7a4810b09de15dc2a79749074e0fec318874d1b1e) (ReplayFast.packedGroup 6 0x391c1ba970901d203bc608843583a250bc0c0437585fa0c44a2f8d84841b0e547874033806610da0cfd7df0cd6199c0da84ba82173fdc81c847f092240ac284904280db105c3228ff2806700047c9866b0e8a5c8c31a86390b461d1400b8823152a18c431c85611eda17a41ee400180da0004085820d033e511c0d383750066180c219403386ea0834000819f288e06a40d381a502165864019855f086a0e7e45d88b9073e191c3a294d308de12ea323c6dd0e9a1f1c35583f10b4510d61ba820d0002067ca2381a7021615ec2a68523298e115c3238651086a52cc74d4651a9663802323d4b3185d10d60cc87251ee90dd6106810b0002067c2bd854d0a46531cb0c856703321c941ba8ded1cc2306c7ba8abe86eb0834000819f021615ec2a68523298e5864019837500da159c6b58647086a37e473f8c27103e2e1221ac5670332064439286811bee30945c18d8b06c60c247cf419f806608340008737033e5b2c2be42dd88ae2afa0cfc10b041a10d43b3876906ea1cc42b381910a9e067c6f68e611cba306c3098650833f042c106854f0a4610d43b387690e6a01b43988567033206740cf8725102a202c309841f1bf239fc61380fb0d0e0d546a68dc102b20d3413e8edd2ce209bc6c682251a060c2c16e87d5049d202e2b3806d041a1d9c21a8769102a0dd44058df91cfe33043988191064261aa405c56700da08343b3843502161da440a854f06ea202a40ace7d0d0239ea405c7310ace064434086131bee3094328c3632aa9191e5648681158d11c6710844f1cb910d6000803307571ce439b9792873f164c2cb900880670834085800100da159c2b2839f00661ce43b487671cd23ac475684570c262b6c0e984350afa1424b23902b216640e2019c001041a042c036857b0a9a00cc106810b000215ec2a68523298e58640cc87250aca0eac5658c291d123dd46fd43ab841a0004a2381a7021615ec2a6806d0756191c3e386350c62187c1facf251ede3f8a1d5c3ab08650e7e106810b000201b42b38565073e11c434083f50af6511c2a681a71cd6180c3e343f580da11c4340839f041a042c00085670aca1da43b38e6b07ea10d4301c3ab0c8d11c62b385651cae042c106839f0002159423887691d0a115c0998aca88e315946fd819903221c942bd9619298e148c2a68acb18523a2404c8b8706c60c8cae0439f841a042c000806d0aca1ce42bd96190a9a00cc318839f07eb1a04328838f88ae3aba106c20d00da0004085838f07ea191c21884330e8a18c40d984bd1e390fd6238820d000215942b083f488e3083408580010aca15841cb8602871f08340858001071e11c41c985650ac2180e741846f13da4022238c5650ac20004106838f07eb3e4c741438f871e01b4000810b041a0eac1c984312f5210cc3a283f5036612f410686310aca158477e43f58aca15844608ad708de40221c7c06d0002552c1c743ab904601147a08f6b0a120e3e1c7849b091e409a1c7cf5509023d42106c0010ace15841068e5b1142271c2b385610002042c2b28e6513ae276410683f507621b74238846f0b46202c8028ef7203201341d58815103a0e3c2028fa50c0640e2405c5670ac2396c036849b10160fd4aa58f0b080e3d3a238c521035612e21fac5670ac20fd472d415382a600a21fac80b041a159c2b089d913ae1594732810b000201b423888a11f2a0fd2450c5650ac2159c73292e92fee2dfc73b8cbb158613840308ef688e301b4405820d0ace15842b28e65000212e4bfb8b7f158639dcaa584e11dbe02f479643f588e211bc28485a307ea00a40228f411ed5202e2b08567021600040368e5b1c46191e3238497092612047f785091fcd191e7f5848b093a409c2849032841b01b41ba8001021659742b3856113b2275c2b28e650abe396c10688a10c8e12e425b8d4b035606940da811d1b1e14841fa9498841b083481a464780da159c2b08e5b06ea0004b2e85651cca35ac6c48b7f1c4e202c73b83110c8d22862b385610db22282713c10b2cba142471149c78002159c2b089c71ffe389a716c46f0d5612da4e3c10b0002158471d83971c5a11bc80189c72013534c218843707e206cc97485a2a00700047ffc3a11ff73fec7f583b320093fee1dc83c11fbd38ee2b285611ff638ec22784511d4e09ac56b4ffb80023e4a1cdd6250975042e00085670ac615942b0810b07363a7c7368f93897212dc0d98745086d3e360e794ac8737158c2b2839b1f1a3e4c7524f8d80023e327ecd58d07093e7eb168f91ab7e0e127bed77b0b453b8e2288a4095c31144570439b80020dd403687672c32511c1cd8ee28c8f13843234ee38002158c2b289fd13f62b5422b8ea11efa3b8a085c0010ac615940858f911f3e3a94a9587671d0211d461a961901b62b545c98fad81de02647854f9f8aca158c7c88f9380da3a8c3408e809f2300040858f8d86ea01b41cdc5670ac60e6c0d281a703a212f43a284371cb237c47388b7d183e207e07784e1103d0e6ea2387370e721d9c25e960107353df62b385630aca06940d392e91cc63de631c84369eeb0d8c430c09901f50e6e2b3856310c23962106c4971fe5042e2b085631d1615842b185671cda578c68680010aca3a7c6b58d9500da042c759845715be5ea405684370e8a181425e83fd041a004c4118cd703e6)) (q (ReplayFast.packedGroup 6 0x207434b866b0d3e00cc33d872b0332064439285650f625d9c3ea835d232e36923d8c3b1000219ec2b28b970f62184c1ea88149103000434b85990b0a00cc2b185651102208c009804307fa32242188ad50c62115c75048818066000434b86670cd2157c44086310e9a3b3c20c8ec29103158c2b280011d42588c3098f4c8f631cac0cc81910e4a15945b08b9706c6184c440957a8b0b00cc00085630aca158474f89ff0b0a1ec461b8697141319a4335966a8f6315942b08eab0abe152476a8a090c621ec2504c5650ac23aac75396231e09161601989ff000216147fe855d0d3e15842b2855f1b7a588c31897df1d9a5edc7044585800227fc34b85230ac21594019855f0aba161441180431f1a2b5c22b8ea70c625f7c0db84368b0b158c2b0856500663a7c000866b0cd23cc433389ff1d560c3c2c286311d4e184c279810a93ff00cc0008a09141e27fc2184a5b904624b24ffc5650ac2158c74f8551186e000438989ff140260446ad80f51422552c4964a1d81ea01ec5084a0f8ac615842b280331d3e000450485110aa230dc38986d9141e2844aa58165069a372c50e8d5b06b23f3c20b8fda943b158c2b085651d3e0fc436c89ff1402000434a9811143a168a507c5630ac215940198e9f000228242a88a0f186d28762b085650abe0c3cb3d8659086e3a9c0568e3e94233d6c20f8f0a9413158c2b085651d3e27fc5008a09186e151c7ea8a111ace372c1aa8e08942315842b295b31eae283e0778b949413053ca1d866b2b66534c8478184907320e482149c782b21b941a6481f903e238644988b9900a0e1a440d02b091a3fda40ec033103a568240fc5450dfd207601980010ac615947518b992aa230ec2a380ef103a15342c08f57034656cc082481d8aca30ec5cc867b0e5606640c887251d621f541b18e0c8c071b642a6874d0352160225ad551000219ec395819903221c942b2857b0a9a3fec6f08c0f16da3904078c3630fa900ce2b18033034e02b407884b50c06511c2778ae11c8d180e2b185611d6912d607885630ac212d430184e11739180e2b08563006603c425a80ad0c062b7a342c3dd2cba0f92301c0010cf61cbc2b18191033a1c942b08b9d0d0a365418886028d0b19ec3e1981328be0bf4301d6cd00c2335a25ac033034e511c27783a10066069ca2384c109de03c405684b50c061a141d980791de11a1603c8eec8c070f141de8fde896b000433d872f0ac606440ce872516de2ad430196cd00c232aa036c06d096a3fca078c033036e069c000855f01e25f7c34285810a9a1a5a342c03301e2202c34284b1086214240db855f00025f7c2b0881d103e2202450c3890d873c443614881872a402240fca1d09c2238240ed033083a3cb2342c0f10066202c21883f1072a1abc0db855f00025f7c05685610d2e168ca1d88c111c2244c3428fac901706dc0d9855f0e9a12fc289843081e31d1401981b3097e00043358397085e02b40d680f127d61a5a078c6310ac23cda036c3c307a23bb2019c80b00da03c401984f90002158421994b3086e207400b85a11432208c34d8457174a230240ec39500022074404866b29a520761f983952bc61b6400081ab09661474389981100021c4c34d866d29ea518a40acf5f2091202e03680f1000210cca5984372c461dccaa586970cd6321440485110aba1e760d281808ee713b47a644358f3a10d2398ca7708ae337a036c0f100661304aa884ef0e621dcc21b8001074218c41ba97352c461a5c31880010cf61cbc0c8819d0e4a19ac3e18f4d00da30545b98d8701de0c44b8447d58a9234dcaaf47738e620004078803309de0e84aa884c10cf61cbc0c8819d0e4a15343d284372ffa0dd43ea8457182a2dcc3b98de68fab294c51c8a9f0ee703bcc1c473181e200cc27783a10e6215343d284372ffa0dd4728845715751cc6019800109de0e842af87310a4616040d4877306ea1ec6bef86968f3b105481747738a8a3952398c03301e2554400084ef074210dc31883752e6a588c60b8e5116ea01b4077845720863d6c55d857926fe32222c2c55f0e9a143c21ad0231fdd0c3e76784171dad03c621980f10066158c2b08395061e13bc50494d3086d0c3e00080f1074200cc260867b0e5e158c0c8819d0e4a0c3c21a8e4716de1614301c3231bc51616b8480ef182254ac34b4435886e0dd631897350b0a0f0c1dd8fde861f13e401940f18066000433d872f0ac61c942b0866b0866180c2b08725033a06442b1872f00020dd4335866d0cb6157c2b2830f141e28445d084352fbe0df41bd83790092599c7698ec91d8e19446878d971ba207dc069846d01e2089c3b944358ac618c42278eb8861f1584392819d0322158c397800106ea19ac33684c10cf6157c21a86512fbe18c43e1830f2e12113c5cf430f861e0c941888c788ca319ac336865b0ac615941bd80491da63b2476280d308da1ec44138ecb0fc250dc80744358ac21c940ce81910ac61cbc00083750cda166426084f9086a0ff47718013003601dc644430f85fa517c5a4830f163510d6074856301de10d417e83230622517c6be4435800219ec39785630322067439286c511021e7409c95b700ba10d46448a5a8c0713042778b9d1d6a578ca5987c31a1a3acc6ca83110d8a21e43e887e5292e335a1bac66d0b32130433d8e4316de) (q (ReplayFast.packedGroup 6 0x15ec5be8c1f0ed21d9c7388e6f073e39ca323c0d10ca200cc000867b0e56159c0cc81910e4a1594323437581a2199c328803300021cac2b3819903221c942b283751c5a13b66f784ed1839199e2a7965a89db39ac72b867b09d90dd606883750ca31d9c2a6857a8c8f395c6f78e6b09db03c45bd44b58a3a1cd42bd430d8a9a04120abd447096a15f2068c5610ace00cc0688c21000213b45bf85670ac2396c73b85651cca19ec3978191033a1c9407785df09c20bf41868f551b120594a2f415382ae054a2efc0ef09c25c22276c5610ace19ec3978191033a1c942608e5b1cee2dfc07788172e110c361868cba81a303442c9865081a3199c32385df0ace158401985631cda03442a88e790a46053c4ec89d70aca3994000867b0e561c9436e85a30cd63cc4a2b94431b122dfc27694c90df636ec44988051be60644392830906ae0e12333c5610066159c2b18e6d01a215445e780008ca3159c2b080330002158c73680d10aa21a5a323c4c10bbe159c2b080330ac639b406885511cf2148c2b28e65000219ec397872b0e4a39dca588b7f09da1bec447887d0d8a0bf4188945f1b11177e01985670ac6158473680d10aa2000441180130d2e1664334866b07f63cc2095ca110bbe107c76d812b1e59177e81c812b1e010346068954b0311034600080330ace158c2b08e6d1412053c4ec89d70aca39942af843509d61abc0c381a9039e2b0c22b8e7518e6042c06886968b0b3f547e7849f1e8913ae36e820d0a3d10be6a086fe82171d9434b4033800200cc085842f096b1c3c34b406d80da13ca217c033021600042ef86970e1a20e21cfc32306c60e7c7c797b8873f000433d872f03221c9432288a086eb1a5c000430f83a615f2085c10b061e0dd21c7c6ff2b165ee21bac5650ac63a8c7038b93110215942b1837509c23a021bac0010cf61cbc0c887251df5042e01987350e720004335810b0a3a06b421b410b80660004387872b03221c942b28561061e042c2ae8eab1d0619ec1ba410b806615dc08543758d3e38246de97b7103d042e187803300021c3c291866b0b321ce40cc87250aca1da42a7861f086210dc05683750216382c61c8f7515b1042e2b284570c26042c5654375871e2b72085c10b207240acaa584831eb50c3e01980010cd61ce439b806d9e9210da019c001061e0dd43358f7100da00cc2b185611d160fcc00083750cd616842cf830f00da00cc2b0839f0c6210bc4048e93034a50fc22b844f159e38c403880c488db03b46a8439f8cce19b42af85612fbe5244b338f3a86eb0c3c03680330ac20dd41cf89ed29a610c41f885a30d5e202c7bc439f872e0e5479f437580da00cc6b1430f80da00cc275406d861e01b42918033000219ec397872b0ac61c942b28e810a9a3a241ba8e850c26115c37d8acb111e586443e8b871d0e1304362832519850dd618780330aca0dd41358aca86eb0004318856500660c3c2b18e812aa230a4036854d0abe026434b8ec32fbd0c3e1ba8451073e13bc000806d06ea00cc2b1855f1c5e15341d084571c6618c4187439fa88e06940d3955c86eb00cc2b1855f06ea511cb0c81a5034e06a41cf8acc86eb00cc2b184c109de0dd45c48e2f1d1e1194662437589de130403685230066000433d872f0e561c94aa8854d06ea30345b58e351c6e11b41928ca688db1b1443d88670dfe0d8c6ef44658bba11921bac00109de0e84036854d0abe0dd4187c69708da0c3cbef437587420dd2236c0010d2e157cb1186312fbe3b3c328841901d2021a036c033000219ec3978191033a1c942bd87a5098211b427784b5147a2b4c5598aa306460e84b66805d0eea01b225ac581034e11b47bc857b09de06a40d184c10066000433d872f0ac6157c0c8819d0e4a12d46af8451138a115c71986310c8d12d66fe8b891c5e3a3c031858488db1e94019846d0969161619196cc896b1594565446d8066159422b97fd1d0900ce2b18565006620742c2846d2a5612d461a854d0f4a2ffc52c8afd08ae0c8c61c86310fc112d6019881d0b0a11b425a80010cf6209c3a088830b02068c4fd8d5f0a3a19aca78802529a527ee397856303220674392856511025d145c94883904e1614236952b006600042b185650a9a1c4c4fe89fb302228746ac482788da161440e80330ac615943f088830a9a209a441d27d0b0922062b18565104f381c1918b928fc311b42c280330ac615943f08e070a9a49f23f0c72f103a1c94000867b0066161423684b50d8a220c4028191071112d62b18565098213842bd854d172511b62b2846d006616142b18ea52aa230f440e80010cf61cbc0c8819d0e4a2e6c27080ef2e120c8c707446d8002207434b86670cd619a432d94b10d3e0a4c2c280330cf61cbc39585630e4a15944409551096a151450786312fb630e430984570df640ac7dd8a59111e034cb0c887d08da130457e86c5104e0c443f08278941f5544397855f0e4a15943a6949106f606a45f78bff17ce511cb8e830b098227fe44787b190fa5cb225ac0010d2e199c33586690cb652c434f82930ac6157c2b284b50e9a3b4c76480d308da209c3f0827b06ba3b3225ac5851102207401985650c621ec4b0c84b50d0a17344ff84e101de3aa24ffcb9708ae28fa25ac3a109691ec601987b109e92056185973c8f63220431897db0002) (ReplayFast.packedGroup 6 0x11fc24b91a286d74a1c945928124de1ae42408e9d1c060d5c6e3409b806e51743c2809a86cf572430f4327a6824d4c24691ee85af107c20b918085ab0c84b5d4275974e0c7c70d422f82c6090a115c0cf00d20744a2387392c52199c099822b07ee296a115d5c90d0908a6c0291a9080e4fb20fcc1f9098e13845cd41f99d1213545c841f7863e2eaa0b3c5970bd1033eb2d83a500d20744a2387390e6e1d3c29196290cce54ac2b4826502ce588c26281e703d217bc7db80771fda11d4aa180530e7657b409980cf28ce570c16788772e2e4d820f4c59d0c3d079e2cd861e83b7058c496416783a2511c39c8667074a24b4099969d07f1045e2c885e68107078cb98406984ca0744a238737008201a403fc07f097901a6b1481d100e217bc0218013288e1ce439a87370e9e596c29186672a56131409983f9022e01a4041820710ee4b04932935d2f92084cc15411780e2005423a804100860ccc198974328f606ac067957305c2164c34b82cc819f0ccc26285ef3062033cb05921f087611c2067c5ef02ce033c6ef8c7f1925033e1b880cf022d059e966982a822f395467f8e491c5636e472086a50c56216a067c3571b5d020e0208043002201a4104807f05f101a62c8806880ff06ac0c040698c3e24b2007c27f05e500363ae811528965e92002d5b90301000e7e6837906fa000c7ce966504823f847fa84131e35000e82382931ed201240ed837906f6000c19b8fab2c9e02147f28083006e0e440028ff91dde3f447e08f47041e032c0f387b50eda013c7ee4005844a000c19b8fab010a090c7b4803706f60de4b278fe5208e0a4c02485b507de19743da87bd0f761f043c988710fde20647a382bf2cea03647e08593041e13b47f48005001a1aec7f886530bd60f6c7758fdd0b7e5732006cd6f064d00167b48003066e3eac042837b06f2593c7f2803707de1ef43c988191e8e411c14982bf1f82012410787bb10e21ed43e5865d0b6a0e4404181db0bbe00143d981f9045d00161be822918a9000eb29837b06f2000c7d5964f1fca0e447b48085006e020c82382930092076c767836f1f82083c0f387b50f7a1eec3e587870fee08ac1188249048e17e400281f705ae0b54007807f018e0a443368ff9001a059c0d0885906fe1bbc1b4400d86d6026c1b386ef039652d2002cf6900923f04107837906f631c2001d04705263da402480052ca63f0410782d303d2161c0014005a08e0a4c7b480490f6a1f2c3ed80051f82033c034858d04f609dc00681f304550016169906d000a09d2034c7b5019e161c03440cf8fb61f2c823829329ae08c4043800d058a12d413d406985fa1ed43ed87cb208e0a4c767804906f20dbc2c685f70bf209ec13b800d022e032406782db0456091c6408069161e071caeb406986f2320478d8f691d9e01241b78069191a09ac05e8a6880d31d8442c81a1038e01a22efc35706161a2a2c2c04906f20dec5f2455f8b7a1782276c37906f6593c14482c32cea3f947fc865b090221d225ac65f1ff111ae20c8415235d1196232922d279212349fe4465a44a126424193c0886b071c0e58a42885f5eac38b41dd83ba02043b643f5803640fa1cfc45f19750e6e9b093530916123c9a0954b23dd0dd6065848f0cba11aa0cec5ab043e40b4acf8d82833307442c14191829e07442a78184825714bc44a40f18a622cf2068c53129721e8c44a40ab907a20c2019c37d0c761d32011c1cf030d00062b380010066158c09580d10aca398c2778e25098239c45be84651971000606895cb01e2034409580330002157c0c887670db20ea42c087a5072a068c28e866b0332067421a80ab0b72180427784b10046168c1cf86030b0a18bc57f85471eae05a4799419d8cd6208c1d0801509de53c20ccc3a70b721c6a0c8c0f101a204ac01980010cf61cac2b3819903221c942b28375074210d4b1186970ed219a433596f681e3000406885650e4a06440cc85670e5619ec019812b0a9e15341ba84c101e2302c57c8c2508ca2ed2078c0d10256153c2a6839b0002159c3978033098252c40788b79170a2e0c5ae973d102a0bf4a2f8b4681e30004068854d0aca1c940ce81910332159c395872f0cf600cc095854f06ea1a5c34f852307ea03c4710976b1cbe0d8c191838e81e303c43ea91971b410fd67308e7f1bf20c8c2ef439f8066159c7108451157d0e6e00085650e4a06440cc85670e5600cc276437589de39ac60e8e5716f603c46f7412b81a200041cf812b0ca215f40d19657096904ae068839f0cce00cc2b385650256191c60e412b80020dd4068839f1046004c019812b288e055c39b87350b3219ac1fd839a82570dd400080d1073e208c02180170026148caa586670ca20e4c019867b0e56159c0cc81910e4a068c0d281d325d20fd409586dd0b7259e429043f595f228ec5ae8b8506c60264217439f80020dd401985670ac60e7c411954b00860fd4389812b16f90fd61ba80010e4a06440cc85630ace1cac01980d10aca398c41180432a960e846f8867b1ce61dd4b838b7d2c4604aa1bac0d10066000433d872b0ace158c0cc81910e4a15947fd83751cc637c4712839f0fc239cc3ba97070002588c1fa803307ee18043b947e180021c4c3b9477596fa074460f80f11cb10e7e2b380330ac603446f880010cf61cac0c887252cb6)))) (q (q (ReplayFast.packedGroup 6 0xe541d897a92f1122ce63888b304d925c61ca83971c71251e26095389167352c65589a88acf159c4dc8395128e22ccbd49772928f117c22489bd1a9626a22b3c9470ace23fc4d78c79136a0744374859f072a0e5c6a589a907d65e24b8389b1137e1a5c231868127d1251e1ca89bd087e35544d44567937e35643748d0f03ce352c4d48d4d135e0e5c1ca8811131a31c44a3862b0ace152c4b8963a9ab31ba468781e7072a309cbb94d5588ae5ea44594d4d82ba1ba4220843f116626f42ad962a9a970e546134c7184ca31c26a0c54d0dd51ece3d987a29a7b0ba41054d37b0b2087cc2f4d2b92fe1f0c5004d0f87260e5449645f9872a17e23afcd0f143e1d7c5124d0f8eb21d6c50d4d0d93c610f45114d0391f21f0c4864cff8eb217647d746eb872a0e5c3754cb980c2418a655c4411165321604c817692e30e5c35386a512e21f0c4d84c7184ce31c263cc54f187131c662789a9137a112c4594c4f8c7a0e5405b87c6987b5004246923098774fec9e2848b281930e60a78d5e986f15142968a16986b0e4c1ca888c984f18c4218471f872a0284051871e983f139c4fb4c1d872e044c08a897498371304805497592ea1f0c4f3471f93a21c7c4a64c11856e4962607c6cf29d21d44340883b2e752ffe34084e12ea12fde1d1818297e71a941919617289e1b125f7c36304f52fa613d8bf71a552f9e192832116d11d561ab8754853f0a7c15b87a2853f0a7c8e682a123710a7e14f82b924b9144e3a6851310152f96388870b0e992f465e884e909c62ce25e8cd3d09ce2cca5e3c27d06652f160aa97c0976b111c6524ba586ae58c25d0c5270a8214e46154039974244cc01c927e974300dc01f917c973f14fc29c8ccc827704ec3ff45fd8bfa17fc3a64b9d882a10748c04b9b863a317a570c5b715c12e5e22b843f14dd2e56359955897270ac4154939a97133284647835719d12db626c8b6c970f5bf458180f516752df66178e011d26150c74d4b6f858a0cca5b6cb1709ce332a5a4d78d16922fcc1b18dd896930d546274b47997a112466f4b3d81fa0b3257fd283252612348e24afd8cd611e22d7d8490b5e4a242d2928695c300fca304adf9ad211545474adda5361aec94f4ad7ad2a503a56acd5515aa47e424b920495ab126424d937a94b70d946d64a59a67e12049a44a1d943a48b424b9238943b1264251941286df0dbc8cd848b2355157e3b8855e9423231422089da941f12d48d884b5082e4612504d20f09364f524fdc5090ab1275e2208df2938b52c41634939888232ea053c0ad014e0fea450c41922cd220e20c912a910349a435c926c90eb100420c9190907316dc87a48278e26187a40fc4d5022a5bbc257481d8466098a40cc6b32e05205e304850f07f9202ebf484789013143cb6a47ef8ede3ba23f0c66b0fab142423c47b3854a0adc15d91de8f471e8c15182b526211e8e902829d23c51e469d084a326e91e1e1aa955682ef05041ae817686130c24ada4585843e5b3a118cfd3035206bc3d18f53030208c40b48f2a846308c42c283ed00920df45e281f3175916163d18f53056a3dca13dcbd117ee30245f442319fa609ec81e82311f665944812878700063cacaa58f53006a20643c887bb07de3dca13dc2311f661e1c001837906f619b41488015104508c67b98fd304de16147d1827b0f463d4c166803b1e5602041188587052d09ee3d1903103523f4c2c28fa3066e0de40d7837d1ea606140b6827a8f471e1caa580028b0b0df41bc9665202e090481b84131e5509ee2c28bc684630a74a2e87b50fb61f2c04083370462051ca61858d204a405c13d866b0a12031c23c478788323caa3c2c56d2b4d1dd6ad182908ee70964104469dabba0d3436f869c8edb366c5d3473b8082612a397c72f174610fc5bf472f887a3e5a395c1ab069903ee3ab81430a6e03ea392c6ad05f20bec14083328ddf1b7cb97468b8ea65f9a32fc3212a9d09de32f833704ed19a686f89388cb707ccb6345a98b5246d420b91888c8f604c3e1463b857e0cca317c1370c07071cabb45f98726079c49645eb883a106c8c3427981a609e22f3c407270d177e203841924fd16a620c841f27ad12d620c841f27a511d630083fc88d7071cbc8422ba6ee0eec9b7400b80163c32067c0cf22b610048af40cf8832101c99e407f882e11aa03ed8132c9a0b22034c1d1288e1cdc067807f00fa199cb2d81d1288e1cdc03480cf10461cf42b4817d298211d425d822b0b42541223ac1b30246573c1498077066221dc1d8915b22c644acade847f092e4584b26916a84575c8c25d81b901b6550a03ec1d1288e1cf42b4807d052611d411581d1288e1cdc0678069096913b6212926a896b090ca8a81e32cf911d606095ce845754ac0e88667288e1cdc03480cf0e7258a40f484bd026659f40d581b31e0e090404a407d8cce0744a238737019e58a4a95807d0c3e1664b75407d8456199c0e8944700d2208c39c96292a5602ec0ae8475013601f449683f9018210da23ac5b7309252a4238c69706ff164c2f4436b8b526152115c069104608ac20c841f251108ae034882304561064941422b88320744a238069019e54acb14965b2c46208c39a86672516030412083672bd24a1c1b586b930261e6416482cd0662048c39d40cf80d258a4a9580cf0456208c1b383dc86df) (q (ReplayFast.packedGroup 6 0x5cb242ccd03142625223aac6d1039a1d5241ac4f313791d6e07883970eb61f0c503842d124223244fc8807106a285c44a8463107e20ccb0b88ea906b03c4216892118f2229468648078a4630e461b475b885a03c449089f90eb6288c63c8c3701e210b4490875b144631e450b88c906e627e44308989100e278c0e888b311c6561441f8833144a281c41a8a292e0e10ec4e7483586e61d6450548078ac622cc4718395072e313c6a589611452201c3ac8859106a28947b88a068eb703c4216892110c2232445989f906e60e542b0875b1152285c292889f1092215431088b90862278a45cc525113e212441d9584915303c4452843d13c52296078842d12420e541cb8f310e8210c244fc89f039223aa430c395072e1b343698f31142d201e315862713c6352c51447ad8a321eae0d1875f8e6a16022cac4ef140d10b621686d10b2910b6078871f08591656078871f085a1c842fc85670b2a5e7238fc54b0a8e27e2216c8c901e217e42b3875d2f3a10b42cac09904d62332216c393072a0d742b381c130da5642078c8c911c603c46a086eb0a4610b42ca871f04d6159c0e08355064254244fe8a1b0bb25a9a38fc0f10dd6148c1cb943b1a820cd447188ee8b2b03c44b881ad072e50ec6a08915072a10f42198904885b03c41cb943b1a8210b448a8455114910b6013839701e250ec00c81030ace0d5421680f10dd6148c6a088c911c616544618807064222a22cac393072e02648b9442d81e21bac2918971035a04f46a083731192238c4f788bb0e3e1d6ca2a8c1d11b5049e0e3975a81e3277c3af8767072a54ac07885810f4a069c2198127120a11044524127824e22ec22089d0824f159c1aa85351192238c2cf859b0b2a261409388dd183e2362093c75d064661c2078cd5b01e2148c3af952b13be1b4c2b1837311920e541cb8127189e31c43ae87ab123227744c283eb2b0a280c5b887f90d4a10b49ec47ab84ce049e0788393072a049c4ad861d1259049e07885230ebe54ac4ef83731192049c48c891d1a9624143158d5910b5049e6ad80f10a461d7c4ef81450ac61d9c1b988c90ace1d740e0835510c2352c4c288b913a6561431580a5108a216c3d687ab100a1a840ba81272f7122e63ae8895117221124c2c56706aa0704464875d028a0e5c3e18985070a200c3d487f902ea561407788d890c3159c1aa875d028a0dcc1ca88612c325ea44ee862b10b610ec35289cb09de280a430c56710c2231a6adc0f10a46277c369856306e623244f989751a962744ac287f904ce253431588591ab31d742b340f18a46277c46483950eb203c44ba8d590c42189421889d092eb23241cb89749ab30dcc1ca885b1aab2744bd48457117503c646487590a461d7ca9589df0da6158c1b98395072e03c448e8cab10b2216c3fc8905112a3dc44864cab872a18843128431120903c62b383550a46277c369859f07260e541cb892d1ffa555c40187a90ff254d407880e9091e5442505c62510b5277e4ab8a0d072a277cbd4843f13a9277e22b88be92af1874687475f8ebe255c1358a0b117e352c22489d492af255c3af85670a4e238ca9d8849107656146a588c911c62744a3489de92af1d7c2b388c90eba352c4ec8cab0c56099c4ab4a2588c65c024efc9730616402a4bac6a50d4e25d23afc75f11920e541cb8a2513be35544f98a1b141a51a47b88a029aab114c22b88c29a57114c5054a25887e28923afc8d713be09943af8d038c4a18ac4ad475f8ebe32ac21e8a0a91d30e5c35286a711d132ae21e8373119227f4bf189ee944b10f450d49df93b2114c4ee48c9944a09ac5128d4b13be11044644a25944a0e5465597a9087e277a655ca2508ae232260fc395072e58d2459c3970d4a22ca50fc319064a1e624fec3970d4a1a9c69549f78aca158c4fe49e786465b124b9c39712e61f0c4e948b38d4e22ca48ec3970d4a1a9c68148e993fa1f0c4bd48e391c6307c47488e389820e5c4f384b9034a2474b9187370afe238c4fb8a1e93cf32ac4f340fb86c603ea52cca59092e11fc9ac48e989b623a26a6c3cd2755247648e8cab9ab635524fbc4e113ed24764f38cab1a9a13041cb84b903560e54b91873f0a422472655c4c11956279a48ec555123a238c474c4d911d127de4fb84e713dd28161b195a52b7e57ca4f3c9e70b3e166c2ca8d591409357e1ab85669ab7135426388da9ab3138446e4d5593ee13244744d4d93de307e60f88da99575c8c39b83972d9212e2509c62713b924762608397097206cc1ca97230e8a1f1c0d5873f0a421cdc013801909c2136c50989df143e3c0cb0c8103123a2324077809907d6446a620c1c1028605d25f7c6cf0eae1bfa5f4c7f32c4106c60d8874c938705341a449bf87660f0c9ed49a587260e544d293ca937b0e4c1ca88752762101c8c049b9856e0ad491749b5a9024d023a4cbef17d110463a489b5276210448c049b58812108c8c849b1a5da084494d49af843e086492349a9838e54724d2d1ab081a4fba2dfc393072a0e5c9d8848b27c907ee2df81fa931b48bc24693fe91ff1cfc38b48b393121f0c50341278b3e166c2ca8397021a049c25f88dc8acf22cc2b388d7872a5ea22b3d7731166159c4e1802700320e541cb87671a8226d44c689a52c3213bc4d797a92a56235c08189b11352310447f498d9166) (ReplayFast.packedGroup 6 0x201e0e2806102611e8e07688d28e4307943d1927a8e0b4b5493d821121b10d460ac83508e0707940f195288c6f18dc13146c58e0a1c8438141358d4e044c3cd87e710fa04d49db86c501d2585238fc5b7078a6052375c1c52ac602fa310c49f091a4d522f1c5bd0b56084c2f145f9a43e249c4a3898c8b7f1d5c79383828b3759241e0859a8b3f194c496459b879e0ee486d4595892e12049de447d8926124423e93c28a0314c42a4853d1d6d12b61ae8d38876b4b2c203914086a307940f186e506a10e5e0e081bf11610e56290851b0db215721c9c3ab29450c2e185836106be30ca185cd5706c62f620f3ccc7176e325c2a18ccc830b115c21f8a3a82cb1e540c04145838e5e1c46f412ba17a0ed486240f18e821c6201cc6db0ece154caee81d1029a1c640b28184804f118c2568193299d006607888c90b3e009c1c98019072a0e5c09580391a96051434b85f903ce204463c89a313221a04a7384010b7e1234081921c83cf04ac01c859f028a1a5c2cd85f906161da46a588c9072a156ca6381e70a0210648cc8395072e122c8c7450187260e541cb93af27721a044f18a170876118c2ca89ce83cf051409580390b3e1a5c6a588c90726100420381e70d024622185c393072a3474280830a8bf304ac0a2859b0b3e1a5c01c8d4b01e223241c98395072e17e440885551a1a0c2c340840127a117e64cd843d1321159e68e91930a0310048c1430b87260e541cb93b327ce122c9f941e7942e0fac4f1414592ae00e208cc6a706161b1201cc0f1072a0e5c01c899f1022079c50d811916e20e541cb8144823300e40f38a1b072e0e5408c8a03028b3dc42fc4119919204ac01c80f1133e0e5c1ca8811141a14b428081e7143605141c98119277a4ebc9e185550e2610149e04119919204ac01c80f1133e0e5c1ca8811141a14b428081e714360514352814d0b3e16fc34d869729ea5ba4b3b8165130604642b3884d061647b20a2c6a5072e0e544088a0d11c61a043438a2912d61b6cba18983144a20bc42481448b7f0e541cb840127d1079e2808397072a03c401c899f102204ac464859f072616fc5b8952b0d2e28a40f38681280e105c9e145bf807216fc37589dc8b7f140401c8397072a03c44cf8811141a04ac471859f07d618845b888071e0616fc34b93ee8c4314040958039072e0e54078899f1022283429688c90b3e0e4c9f393af0aa61a5c51481e7082e1a049fc4501825600e41cb839501e2267c4088a0d0a5a232447189190286188450d871f13ba0fac4de880716e2280c280883f1066585c473480789de10ec4e5471f80720e5c1ca80f1133e204446b891907260e541cb88c701321bac5b8917f0802463a375c395072e3dc2310c039087a277446b8455118d17e621e89dc807317e401c80f111920e4c1ca892d0c220904375843f08ae1884bd48265120a159c42c94ed125e07046e94621872a1884a7081ad086622da375c5532b5e114c4cd462188ae22ba01cc393072a00e40f3888c8b371c7c2a28807124100e60958039186a0904375852d0c42166a375c6db0dd620d438c87671a5520d609595af0dd624442a395290ace23242cf8393072a1a6cb3b989312f60c2c3d8d34f22c9188601c8c35048253840d181ad035604ac23186210eb71d9c2c04621872a0e5c2298a01097e1d143e3843f13b100e637580f1132e04ac29680f10b3e009c1cb859b08c600e44c987c30521166e1c98395072e4f9c9de840d233900e6095852d01e20e4c1ca84631326166c98c93b3270a4a3c01c839d028d166e1ca839707d63dc44c8442da6ea122c9c742698e7e1c62095c2691a962744135812a84d327cc1ca843f1aa904ae22088ba81e323241b9842d0eb61d44095890912ea09a463c89eb0a6603c430989f31a96274442d862b106903c63ad812b085a09a4078890918f227ac299859b1a1e187c6a585672fda2742134c12b11921d6c3a888e313de14fc13484170c4109a6078859f0d2e1d6c4648751025609a44f7853f07260e543d886f5080a4dc241ac26712991ec64f788e30c43159c5d2884b2a7509a613483931abe4dea134c3950802357c9c54145aa76159a095c8c90eb6151409581450ace1d544fe875111c61d54b8e897f111e0c2c3d84145919203c4216875b0256188463c859f0d2e051441a8566828b151434087510da20e4c1ca83970d4a1a9c4748977028a09a4a738f7112e520d62a2875111c65c74447887d11aa5cb2310c5450ea2238c48e88f90ace0c2c4ff971c825720d409583970f861d6c2a288c90ea21b442168373107631e44868565114a21543108395086232ac48289190c56099c479483b872e1f0c3ad88c90d02167c078869709e6238c4d2483582560e5c3e188c9085a238c48e8c79106904ae168875b0a8a232434087510da2167c078869707260e5409586a511d2051413493b907d625cc6a5840503ce4f5a134c4012ad220ec44484170df504ae1cb87c30eb623242cf80f10d2e17e44fb85450ea21b441b98d4b0256275445288550c56254c638826906ae22fc0e58861064224d2452c75111125c742b3412b8a8a1a043a883730256274cac2885b0c5620ec4a788892e3a31c2095c5450da20e4c1ca839708c604ac9e193e91076102c44486fa913f0714b5548618d021d444718385071e1ffc297887d11d2))) (q (ReplayFast.packedGroup 6 0x91413681ef011223b20f7c019111a1b443ab85a10b3a07842cb966f1efa4b2c93890cf042224cc453972b0a66200c3fc957883d3001c0f4830103de28841ab899883df0c04461826b06a20d5c0f743ef927e0d5c492439789b6402a180c59d03c626dc121840b072d07a6180892903c6090c1f781e1002e07a44118653083237321f7c1e1228245c489696470426576a1cbc45511610c061808a21039a24fc04181e304860d445138627072d0d461358350872f18440f08a272c8e5554965821324e10d4622a88ca8603078c121875706a21ff44338301072e16741f7840b84d6187a1f7c1e30486020c122801f03c2005c424826c872f14fc49b4351870e5504b6d43018eae001c18086650e010ca622989168603078c3688999048618440e6875703d21154135886083df1154456417783de001c461815d134205dc492826b011105de180832906a205dc2a489ac82ef05dc494435183c62354121432984d60e5a0bbc1770f4e1e2404181e104d622c405080bf22820c1e108912c8603152ca5787fd10ce1d5c0f188c7174907be003815d134207bc14bc26b118507be041824504da24fc044c1e1111a60fc0f186530485001e0f281e306a20d2c1a488c90d9a1cd409e81a3029a07bc4e0893f130e285448f83070382001c14b80890a090a5e422880507121d74515400783c6001c12140898a4614ac2c08a20800f07bc49f88c9130e07940f18349029a247c04181f303c2001c1949140800f07bc49f88c9130e07940f18349029a247c04181f303c2001c194913a800f07bc4e081e503c60d240a6891f06be25b449f88c9130e020c0f9830703c217ec044800706020ca489e913f22960a5c16291128653167430f826b0132232a180c1e1225248f49278169058a46da003c33529861f2c3da87cf0fbe07bc4e081e503c60d240a6891f06be24fc4648987010607cc1a881e1000e44a40b7855b1199001e0f281e107de001c01b913c83df07940f18349029a0c0419488c90816235c47e830701060d440f9813d06961b3419a82430b7e23f41b088f503ca07840f181ef225244f489d914511a644fc2fd80890f9e1f2c14b87df0f6a444c162914b000e0fba0f7c8fd06c2020c48781e503c2078c0f788db006e103495992b70102535c2c38629028e026c283887f0fb22112206c1e103c6530c46c840d2561236e0f081e32476530c92141ef91b21f2c3da859d03c2236c33181ef25be194c30f48db83c2490c206924091b3005c41148d7810607940f18349029a0c0419488c9081607cc1a8833503c20d8c12185bf11ae235489448d786ca07940f081e311ae44f489d914511a617ec04487cb052e1ed488986632a96450a46bc36311ab167430f809904d622c2469c1e103c644eca619144919b07849249147035a068c04182450cc607bc96e92f10ca6592c3d7c0c504d919960f188c68b7f00642d0859d0b2e3df229bc6650f5e051a205c96f06c623da194c92906c623b2180c08306520c040f985be865307940f18349029a0d2c36688c906a225bc4bc853711ed0c060f088c90b7e102c149830106524aea2dfc1e503c60d240a6834b0d9a0d44494893311da14de0e08537118e5642205c35103ca078c1a586cd069205340f0813d119a23f447a890f0eae0c1c1c188030ffa1fe443388d30b7e1c04ab4867b08160b34aa592c891a714bc48348cd86a223342a4853713d123360f092cf06a207940f18349029a156a464c1e503c2078c1a583490e7e5b92463c6110485230e2ce81e3117f187c121483583ca078c41a48bd842a491a45dc81909e522e60f281e110322792430cba51892218245bc9db087a286245ac91306aa2662459c8b1115a0d54451486fa58a4da4109926a90b35ffc4378f4a82f7206427a408382f6099c132808310b22842457c1e1115734dc8299050915344fc895821120ad22960d98262911b007c00b807290c322f41a888ac90b70d5cb954859887e115c45a4083816e18f40414721842645e20bdc72111e2251442c895f06c605ec00f81e1002e09ac4918bc91093194c424485982f621360f1884b8c3a090a390c17b1096255439085231521212e390852302f614fc293895f12a21d9430e86d90e351c86426894302f609ac455872108aa2552408c6d12b211c864a281cb1522154c4a5895f0eae0d5c36888d312ba0c8c340838e82f705ec39088f1102254ac4aa481188a625623d1d3a124ea0a94985472182f61c0c4a1884b128a25643b081e503821e8c1aa82cd059203a417e87208f4725043d1817b0e06250c4a2894106be07044ac876110c21c861c288030f5254d4291817b10962564229853512aa25443b38ec082f7212c4a2895f102223c41b1817b1282216440187fb0f521fc442d895106a2250cb10888d01d20a9c390485b928a050c29b8a0511a505ee4af8945102223c41b181c11096079442d817b10061ea416680e9111a250c1a889510a6e3102446c9450a9654d242dc84b03ca0bf416448119096079442d82fd102221864a2831511a5216e4af884d12861b444a2835712b21d8430988d31296071c43687fd10ce15143804859928a57cc469484d83ca078c4e1484b92b219ec4ae894b11a625140e3832309c260ec491484980e660fa41fc1e50b2e4c34987883b8ca617a241ad0b1066e42d2408c2c91281) (q (ReplayFast.packedGroup 6 0x15b40cf41d783ae427a128c75d04a10c062db836a85b716ac42841cd839a10d2007c11b001d02be00c8245010602ba0efc5712f7d03960ef80e4852f00fc1c54271a1ce5d72128c3232125092e0de955e845b0c8cb544227863a08b20fac3152ea907a610f973283c71d5cb8e41d78436613a0e1c547180105de10f987682930d4c604410982925f32069c0b500b502263ae9692804b1cfc17d4007800e21340e1824b04a205dc0f083b502ee0094125825124e2101c8964025810607d4044824b03c6090c308800704a22a5c0f480bb021205dc0ae85a103ca00940eb81e1041e084c138881908f6059c41f939125fe45e41c880d3044e00dc7b34271810625bc4c0862710b107a6084808303d2089c12580bb02ee02240ae81e503c2005c0e181f3256a48fc8a08271013616dc20541c3838624ea0f4c24b021205dc044800701060ddc0f281e103c64abc97b8f9b03e60b6c169892912763d2c12886270ec21fec54b88550da624ca084c1e9021202240f281e3000e54a4135952b060105de1a88251000e078c044826b03ca54a4a95817706020d4c14b80a906521f2445b4329815a1f1a180c99d08a6266214bc96908a6259a128c019000e02242d0859d0b2e50bc7be81ef8aa2008a0e1c089000e114ca95893682eb018405f410983ca078c0039529115a115c4ce408981120c040f48175122e115c451408982ea070c12888fd0112078414b983f11d902260e181e502ea0784084808924ae4ad40f7930c821305d40e1810903c247448de920103df084c476408982ea078447a80070386022412888fd053223b40f7983e84a3070c0ba81e104a223b20e1c1e503c6001ca94817511f6070c47a835311f9070e0ba88fd01120d440f281e3000e54a40ba88fb0ece0784135891711da0a5c84382fd119e071c19481c312010ca62ed806710690a5ebfd8175000e022417e81ef8ece007c00b88cf00ee071c0e1d61909de241c48d84c12f22242a0bac08302ea0a5a084c025002e04220bac1c304d602240f281e3000e54a40f78925125224ec0e0878710061ea40a087670f4a148c498817501de23420f7c1c3000e07940f19529124a0d5449441c38112001c0f7854d038507be0e9875b000d070e00c808903c60c0412180070ece0794a9485a10b3a165c7be81ef03861e940038713305d07be0f0801703de0ed441185e70426177a128c88d307d093e3b3959a8497020c122826c8387070c4c5835f12c5070e1aa835912c902260f4808902ef26ec22989b6811307940f180072a5205dc45a81e9011207940f180072a5205dc45a81e9065102261aa808882ef078c003824f081a05dc4258453130105de20681e503c6001ca9481770386262c0f281e3000e54a4041824b03e62492125c1e503c6001ca94808903ca078c0039529010609ac45680a104a1070e0f281e3000e54a40418627109626720bbc40d038615840bb800701060ddc0f281e103c60fbc95a83390676189c12583412a82200c0d08113109623921a0c1e913750cee19d834108190cee0f281e107de4ad413881770676020c206856106ee078c3b1954104a21fec05088550d42090c003861d065207847c48049000e150422992cf118a25a40548be484a35504a53825087df103404181f3000e2f2430e83ee838707340e188fc881b093c4be840d010607848a081f3126d103604181e1002e24dc0f984190817208c964424f83c6020c0f08017049e26dc48981c1081623041358a190c4e1d8420682430c2224dcaaa84190b9a208c6e6440d83ca078c003952913325e742a389ec8817093c0f180070486187422b8a18849f001c041824503c6093c425826c849f09ac127840b0a820ca2205c8b92a1105de0bb89b7068307a4127c453137505de0bb81e503c6001ca94808306820d5448988ed0ec610343b2826b1166028422489030c62574c2e6891b0cbe0c843ff87fb10fa1f44127824d0e5a07cc20586c8881b05dc1a083550652244a205c8b911ed0d060bb81e103c64abc929840b122624dc0a081c1041e084c1c087fb0fe207a41a08a190e52555420f914e8817078c92981e1255e165c0f483ef042617a497f43ef88a624ea0bbc1e503c6001ca94899902ee0d460418297848a09b40f4c1e31096001a0bbc1e503c6001ca94826b0113114c4ce400782ee001c04481e9125224fc49983ef052e229c0e584052bdd07a60448177000e0a5c1f48083048a09b40f48a1507d6309c4f041e98106091413683e903d20d441ab89b307d6309c4d3435187d226541f58c27131d07a6041824504da0fa420381e30486194c0f74089800e07a44948083048a0a5c458826d08aa26dcb3789a1011107a62ce81e3117e078c121800702ee09ac0f481e1002e194c2038401104631da0f7c1e1076a1c8489641e983c624fc49288a70eae216c3fe8867048618442018ba482ef001c041824502ee07a40f7892911fa0a5c1a841ef83de268414b83ef010609141a8c26d111a00642d0859d0b2e078c00b82432b96194c7be88af0832208c86e927f043e4ed20f7c35103de249447d82970032020c12285a10b3a07842cb826d111a59bc7be92cb24e2084486743518032020c12285a10b3a07842cb8017127e247c14b826d111a60fc329966f10463df49b88417271107be14b81ee860309ac0b341ef8106) (ReplayFast.packedGroup 6 0x265c189831b16cd265e4cb87988a87150c70149a18d5e172a4cfd2bd24c2267610993449337085c10e92409333083c97a4997864a0c8459849958bbe548a4c9c415083245921a0c3412255264639e874b0cb10f162928c44825704ac1e883c526891a3e39b868e825704ac85d498f85f22f1c17d498d880a46524c5c2e7066126261f783308fdb08643f64987962a32fc1918c94930b164c34b4983a19a0ee48684981b08e4b824bfc325063e37a24bec7cd09e925eea6892e90bd925e61fd892c92ef35ac4e44975800e00a24b9d139080e4a42303c60716c525c66cc935092df023c014434786f6048c35981b9068e1d324b6cb0b16220c5c590496ba536088484a496982461acc13e82fa92cf1f64583496580b617ea4b1c8b911660b3249bc4cd05ed24a649b892892c3160427b495f89ce35424aec4cd05f5256e45b85e88b67322c3688ce289bf16cc2db84df255525663a381b50979138eb508ba716e6138c5d1495781ba23a24aac6e52d59254e2fe86e692a3172c1c8494f91721a6248fc01b123d253645f94f092975bf45c38b8c9293016410248158d4e20524a3c4cd0e9925162609794823b523c08e4943893e234a4a0c8d30946360249fc5ff0dbe0e423c2c7850d5e0e422a1cc311d2a150c74e41298252420c0969100927757dc56b4937a99a413c0969060926b18a4bab4933891a128c8d1493181be53c2497d119224e122c88e4929a99a415a493d1630d72459a492d7af2435133635886ad072112ae25584cc9247114c49146098c121d32491c45515c5248650e93c8923f008409249199232247c9d286bd272d247e35d86bf273508ae887822a923b4cd41e890b89237469cbb7918092334ce499a86b92661245e2e5840a922b510c4964913800e1d942ce8716825f172469e4129825e04a4916439589660e542ab486590ca52442aa47818f0200ba488d24b0665243e1df94ee921b0abc7cc490b824a06e2484d33905764792143c2870721241e38688b8920b1c9419847ed809616f43f64903856649ea480c5fb037123f606c802891f723ec47e8a3101ea28b247ec0ef01e6293247dca3d150e03b452b48f991f244e42d2913691f316ac2d891b091ef2f443cc48f5812206e2479c6290a311db66cd8b4b0ed923c62f683330662170cc3948ef9ace5992476c3b5097123ae15d939a91d322cc1464443888a110c75e48e7888a308228bc5170361088e11183888a3f18a428f48e58ca617ba0aac15511c7054401440e78236039a46ec52b0189236e76e98128f8b1ecc3e291bc80eb04cc03a48d991b2236c5368cad02662ed246dc459088a29dc0998cba91b332bc66f8a79088604cc65e46e187e21b847ac87c691af554cab294ce8d8b1a042a486c48cbb02bc131405980b2015c0dc44698cba11a246ac7cd08ed0a9e1539470820f008408348d391a62354913849d2411235624284872425234e910923291a3023c0dc46c78bb20c9436348cf85765352466c1b90bf604022b4c56917c117f62b485fc8a2715a4289480b8ad2202a465c56917c91dd62b48774806715a401948c98ad2573a463c5692f1523162b497e4918715a4b0448c18ad25d2245fc5692fd122e62b497de820315a408048b78ad259ea45ac569297921962b48864916715a4ad148b18ad257b206fc56901bd11ee2b4847a821f15a408748af8ad254ba456c569298109862b48260910b15a444248a78ad253ea06bc56901ad1d362b4874c837315a40dc48a38ea25c6a446c0ef09c25aaa443c1c106aa3e44a9a487fa9ea1a5a337c5930cde55cc17d487b83be5e6a431c169013515be1358f428ad72d7c5c8835716a115a6a7f85691e5e15ac2b7841f080e40ec783901a90c31edc3b886b690b7094c1214859817a05da428d51f05f5213654f8a4f1579212eab8884984ce547a422c5930d3520fec068862899b290c51f84cd148d1f7e3ef831906262d6a3efcb13062a324a29bc3370a6d15b63ef8c188ad315a42b689c889a3134474148358a9a1e92414c3210bb221621a8c88706a11f7ebd88bf88fb333e4579835715e9009e44887f9111e20cc01347cf8f9e2ca42738d0a8f9f136426d8b2a8d571aac5b68ccb09b62c82355cb1d19c2138466344cf899e2e0c2668b7a899f133c7dc446981961234234411d8d56047425c47cb837e152c64246158226045430a47c9813203ea0acc1590dca5d02012d74304fa0fbc012475b8aa61d6c66747c5a4f60a9c92b47a7816a00a23adc45508a629cc1358cd08e771504805472d84760e42390c44b2d7d1aae25b8d6b0d560a32380c2672cc90b7e16f83ac8b2f165c2e2805b00511b7636c87168c2b1f140fd402f805e1852332c6c7094e20a443d466189c2118c5f9401980325eaa32fc0190e7513ae00c84ea885f0064217462980321b720a9c01902a5001600c80048bf70064adc45e780325b8a2dfc0192f75168e00c957e8b3b0064b4745958032601a2c3c01929a5158600c8c6c8a7f0064ab5452b8032550a283c0192c1d141600c94d888f70064a4c443580322d32206c01918e5102e00c94a087df0064a1e43b5803250fa014c01900510e4600c85a287170d8cb62958b0d89039633080e486d72064198435180923ddc10b8f64868344fc1099166836306bc0d8433b8926165219cc757174909de1508276833f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e24b7c2e301ba25bc0dc4d5984fa1cae395898e9aab5994496479d83561e726a6c9c905ad352e2dc84029a931134c484d4182a6148269ec6290a39198e15a86629443191c279494395d63af42248e7c807b00f488440dd81ba28824a0c9a111a7202c412c6290e991ec64a088d30942250a204d34f0f622094204915e9a7713848f74925924a104c21292069a6f18141fb4d2bad0216643ea4d218f32348463085d91a7d34862ee97369a3b18141fe4cab904e1c4c7b14bf3ad3e32ac5f940ed96d634ec0768c0c8c13537445c46058c0a182209bc0ed026d343e6e781329a1b161c0994c639aa2402c6984b4598d610fc6314a85968a115c21f8a84968b2a3c2208d488e631cc422a845314f1072609b81c92a91178e2f185ab1ef5293e6b4843d1a911f7e52787df168a34b2681c0332d3209824b6c31b12da2e6e5cd8cf986465d3a5cdcb9b1941333e21984312bc6069c0d994ca983f107c2029192918b556c4624825a69e456a01fc03f183d045e08b861e88d3480493b93a527224ddc7d3882508d132ee3688a1099575a7cb0d849f282d32464ac8784928f0dec4a34c85abc6245263cd1a502d248a2639c0a92fb531c630d84cd189d31b6bda87c2989f02a44654c4188ae332261cc8170e99097e097825f0e990b562a8818884eb61a416a8274986f5a747f685a283ef07dc70f4c35acca3086af1944289474f1c91584a32821307e01b803b223130760a68a0098133024b324c0f82c6271cb324c09938e3e825f6c48527fd06c65878357164506be0e78189030206bc46581b091cf325c6668363176d227644e8c1311ce311a5a3c3631b3d1c865f68c3306ae2ff2267c447099d0e7eb608b472d821c841cf4c018b0e10da5ffc97f31292fce9ea84a127990d3613e834d0e7e263a5f8d4bb114d2f9626685a297c30054a8042a385460ad414e91e085474c3415192008c77546c31d440d85c222cc2064bd1ab7a4f1a5d2c27d069518ee1fa804100e6168c31d969a911b06f44464863856a218a330c75d0cc1009e297802697231d445d24005800e00125c1c1c71721255e0de8b828dc306d44ab466f8cee19ba08cc75d02310036191800c85071b7c14146358c6a1b8241ac76710692f2601f9612976b001c1c848a783e2229a5d2c31117fd1a760a6869c9723131cbc84b83822a51d25bfc531181d03461ac80d0801b13540064561800e1582283d73f0a0d165696b8407228510360038595081a172a5bdc44108aa57c45bf84d51cc910464e484109427284c2a28c4a96eb57d45098c2c914322849a24b71864a2ab25a8c2b5056e47da16bc2d7279210648d4428782a20a1a595cb5123ce120c99f4a239656288a5b6d3c908364f125a8c47f093247b24ddd69b137528ae0a095a4945328a4515836106c62f725a6c2b70542496a5a5cb4b16c634cc18c8c9c96972d2c18a831316392d2e59c831f18d12d1618f8b3294b70bdcb9f83ee8c0f181c52d4937926e07841794567883a10548b644038806159a4a1c48912864f0a595c41508364d1a583c3f707f2164400d820895e7332c64b8323162d2b5e190831f16552a5e190831f1705181e303831f064a385a52dcc9d19c20c8c58e488391064982527c7df18c128ae6998365180528a66258e1906be35b2513ce0506ca2ff21c7c751071d2896a7b85208b475cfc2d1431d863a380a50dc317062a2e3a4c9c993143610748ad42ff98b60bfc18a8b44850f001c143834e94474d9420b9342944303840dc428385060d2a268c4d11d29285e003852a942b285c50a4a1b93264d0a50cca19143634cc1ac8da69437561c1af8d249433300cac38bf0942f54941b18355192128565e195b11761284e2a3854b1d2d28460e087571fb105e6adf8178941b3a5c6e183571bfd282e3ab8f8f10d9281e5ce8a05a34a10649e2428784760a1c1a644ad895a34820a4c14914b5280e1aa8db89403023c11f49419b022504a9988d293ff2f5469683631a8527f606f880a93f33ce40c447858f0a1d32144d6d7051127de3b2871a93e702441fc49ef80b208224f6c40521b906c60a781b093c307cc4f04901839e03040378071120126c607e80ff005126be97789af1361254e3ae81c7022a56020d8c1af036205344a949eb93d6086c10a923e93d7423410790a093d327a44f59277043643524f5c21d044242324f4d33524be087c85c49d193a2497c91f821724ed27464e8821d041e4b424f2d07323a208448de43838eba0e0a4f1c417083e45b24c1c983079e0ef49be49e1a94e538a4efd4ab21752776932935d043e4302233c04108cd276e3dc945c93b3086c10790a4914f0124453497f92fe2d6c1908b7493ab27549bb47ed8b4e1fb24ead0cb04324b224e9c1d30189274695d82132669273e0038187031201042fd49cb899a263a4e0d27521a6087c9ce49bf835602541f749bd859a05de23b85f8810f4cb485c925f02ee4cd2005c00b010d26ee1bd83ef005206e407082fa936f44b420e9274932b0294a2845df8bbe265489749b3880246524d6d0c326c6087c93349a796a6107420a8c7688071074201841522f9242e06b8102915b22b448549a58a8214e45db49a38eba5e72235cce91646328c6668cd5064611aa4cbc8b90d2d0ee61dc89bf27520eec9e343b987820ee46a648c5918a4ba41c8431b943e) (ReplayFast.packedGroup 6 0x17e4194856b077211a20d7c07904d617bc26b81af189e2e74a069229278a502494c83c3119d06be26b807904d617bc7db969d13f23ce428a81e7052a2e749ce40af80f213e40578767189e1e92057c0790182030c0dc829304d617bc7db969d035e062428a8295045602bc653429595521c8414a8e048a2b1ec428a840288d3388471a8ca71c66377c3128828835f13d425484f900f2030406181b9052609ac2f78577035e0644286851108d217bc5a4844f181106be03c80c1018606e41358fb72d3a056c63981ae88d311a42ef8d8118fe0f0cade4c7f9b2e3602604c5df141631fc6b14a0b9966324c1ab8c82936f0d841af8c18931732cc1b18bb29283402c6ef48d386c628421adcda706b638623e2d2cd30351caeb1b96431a850ffe1ff84028cdf388471884471c65072623a84028217042c5ad8de71bd637943a9853b0391042e085900b0a4a14ec724410b9b660d5c72740af936e56f46e6408f815e09ac047833106660b04337824102161cacb2580430d1e5a6c039472b84820f742f286570c9e22e4a83892c8217090419982c10662099c13583f528921a3cb59969b021613cc3b4865904be1cacbcb410b8f86206433595730216229a337c08f015e090c2f5c61d0c9a19544cb40af811e02bc19883330bd601bc16080710cde1f144699875104625024a1ca1516921764628494188e20f72469c0af0182030c0388331011e0ccc16085eb04ca01bc33788d30482351a469c0071812024c099874513751f161208071018222ec411800707ba0dfc60089148cdf030c06082e913161f140dc45eb848602bc1988333011e001c63984112c4502be047800707ea09b4af183310bd602bc120825504a62454b258043046e262439240af800e0fd45f0826d06660b0419882430c760f740218073131202bc02a95968c7720eca8f9739114a58722f5c3d7011e09b419983312bc617ac12089148bd709b400382430ad315a42cc86950c3d15a628286970823186c6b4408f8666023c20883311ad6048c3e183d70ad218ec5f082670cde11e4496850900ff01fc2f5463b866235aca2486b30c761f0cb768be1000e09b4469876b1ade090cc288255046d234e09186b312820bec12d820111a5250635982e105025d644a045698662023c2088d6b2892250c2b445958d02282a2b4c331011e1044359863b1ad60f5ca2496ed07ea001c1d8826d2bc616e4c28935716fa15a4af2839f08be16543408419080246625bdc4572fc12aa66e487208823104455486570ca60f6c1ec8b7b288e069ca598c769a9b2b2c51e84d515a52dee2088aa90ca60f6c1ec8d4c955310440478d9b1b3e2dea4ebc9d708aa10f455049d793ae2aa25bdc3310d1e18ec1fa80071b5a010c1eb807307de0154af5898f04863684bcb86590ed208a45bd84aa9b5b0fd41ee892d1b4a1da427945eb8bd64f3c20f91829b4b1964a5197809b43090c166827d0e01367e13384109b37104404789438caa193419880070c32133431d840d881a0b3229fd21930791046047894307b25724208826d2bc60fd44bc441192860dfcae483db07b2023c13695e307ea001c41d82410a7e170c2e28263034e16e430f88cb0afa10424a1c08f04da0cc45f083f5000e250c021807307de02bc02a8725046d0b7621f82dc9b33120424d91c29acf359ca028483246d359e240849b2445250e047826d2bc6250c6b38d83a886090a6b3c943125920962bb88250ab5250e6b383dd011e09b4af1833105260fd400383b10482250cc2882cd0b720b94140827d08ee2df46c14d9788021064499911a9b07001c282861f04c617f40d681a70aee06043d88d829acf359c1eb8684846f1414131823712a313344a84d958bfa187a6b3c4f307b92df600c85050b95250e5f083f5000e0104a8d82bf07de02bcacb456986620a4cc288d6688bf250c22f8ae7089639e222fc44708be2b222a1c04102fe05f42b441e78a862df42ec81e69b1f107ca0541c3838630b26c6c43f1cb5362e5e280289a8f0f5c4964b679a8e2d9c26384d516bd2d9e5b384c91c05351e7068b6109c237ea694c4e1163125be94991c5091e4a7a480c40727e1023e04783328f8b06ac17d8253291255ca081c453087e351a047c901000e040c038806f018603043e28029011e06e44b783310246030404984331a5213cc6c4c9c9045134a603483d7122931b62da941a92df030c060890100e201bc4b749018486040e120807100de001c06180c10206001406b80290ac217ec480826b012a1804694833105d6313c30f42778f6a1f6c13b496f800e0cc4199896f0f8a60b2081c00700e201bc06180c106620ccc3e280290206048c3e18c6d112e604c166410380e201bc00380c101860ccc3e2802906620bf408182cd30a20b8c172828104fa11dc0dc8897012236240548c4f0032208c2e583db061e10426c4c61104d60d9c2ad82650d0a0f5c3d897f30ad7017450a8b4919e2189ca7c87210ad61d642ec81bd30d650746fd4bcb8c4e18945e54c77922a090a3e2c0d701ba0b3214fc29f0f8926ce20c89b28b2b165463b85de9b0b44b420c926e9b07177cade85951b0231dc50a4d81a6e2101c8b64d7d98a2301a01fc03f28b935be14097ca9ad31c3438389469acf0e7c2ef8d63ab7a165463bcc770426101c9da4d5f8c3e1dac2fe4d5b82c6)) (q (ReplayFast.packedGroup 6 0x4144110913696b71b8c5d24a97952e37dc1928b5c9377086c11092a0926731745d6835518bd24bea8595312446122c90743b7a1de0edc9d683bf27a91486314852082e324bc49981712311100e7838402853729ec53e8a4b14e629c45bf8a7485330a64159829b23bd0a669028299262122be457872d137523462058716902b324c6588c7519662ecc40a8ca68def1bdc7df408b811623424ddc8af1375230e06c88c293b32e3c5af83171669246e00a894c87a7246c1e99065078e416a1e9c3c907a6461210ac9d9042a43aa4eccb5b17fe27625adc21507c129668b584192691276610a8cac92f71d44b7f42158ca60852354c28111a90856688821510ee1f3427a85e50d521da4327897b0b3d144e5b889d8860712c428942ff98b60bfc5ad83031af51be6a7886688def3d9414e8fa88c171be49b686f726c90d161a2860a93ff5f4cb698a508217042c4ff483f811a0ff2354ca590d5220fc5ff88770f9a13dc10a8653285120fe41f8cad825632b253bc451089a29da5b6cb6d082a105ca054d9f92da344252cc83f07620f9c52c8cada10e190445088830b5632b439981ea85e70bd417984cd036618044df4d9b836626fa656c7b70ee217842de92bd083244fa63fc08d03713146af48edd2da92d669cf916d26f2109c9ba4a5990ee262e3e684f290f30a8415c91dc907f194c10a84f30f9a376a360c8790d811aa6354865309821a32354c4c1042913966498bb3194e32b4a9b898b2dd255b210ac6a909ca08541338121107e5fac5ff46a98d5226d24d1d3452176087c93046a9842a099c090883f09890856272864107ce08541f3887717fe35ac2629428842b085435490871b3d20fe27283e684e709cc7844215842a4d74860935f25824d042de94830796178441f92649153001c2059512836306c4588481799622c4c26a8ca889cb22a4aa584e50ed2531c45483a7288e06a42bd864f125a205c45b897b96b2090a494ca592f4d22a62728769288e069c0d294c70af6193c133826b18fe22a443b8d6b12f621dc4b684370a460bcc13e8929025230245908aef161e27645888099134524a65798b6712522a5c2208b70915331fc13388a912f717147ca82089153193c2728769288e069c21b826b18a225ec4548b150882366a6d4d0c920e2123c85f4da799862c5c26a8cca9afb208c00a880a98ff34441ef859b17fd2bce5798da916be0c9470149299afa13842648cd2825324a40944b7198fe0c7c5b84c7f946e0c845234b5d952e2d724bdd60d1253107c4944967859259cc16744e592ce099c13580072fde3b9427287dd0bda549c00985c312f6314443b82f9045206cc60083fa98a343049af934b2582458c93283bd017a5ad24bdc5ed12f606cc7bc8f4289cb13944da8607089a2ffa272d4d1024235ac43b8c7f09c9259e13589670c0e314422a89d898a30f7c4b3826710ee35ac4e48c5092cf259c6d390c126be4d2c02683b124ca458c2d880bd2909369e4b386aa92735dfc49c8a7692cf0f7c133896718a3208c008957118112d66a83870102c6599c45989c692cf099c4e48121115113663cc84d909c22ce23dcc7b903d51f663ec896716d20d545ac425f98a2097a4dbc01d136d182e30586e69b3f329c58984e11961366e53d8a7109c228ba6cbc8a713dd30a626a8c289b030b3c4b64d7d95e62c642638b209ac71da43194d5595c24caa467c8cf0f89351e314880a9a87415c8b3821f225512064a08481257e08449314c83886e02d4ab848a9a156107c4544c7fa156277e20b89de98e722dc1c84c09917a609a4eec4cd05f10856c0e821513ba42925c9c63d144d2aa653684551959085610b821521fd2776110821525d925ae05e8a6c928727744b5821d1285289e05b826293b328bc53d832314d526eeace8390936f006c0ad805892f30044c0c48d5899a0bd2349c8d52c9d1a361f384d68b131a4c2c4868c924f249c8b54943843643fa394c72930d522f64ec88bc9283617493643298b0e0ca2484d457096e12e42e496b8824335ac102820702424ba245ec8bd2129233e5c99273055a4a7a414c90924bd1f169329331056e4d82390c0dd051d19be22b8453151915ae2c384308a2b44e40b491ca8a0328545a489430bb2097a233d399083e45d2217cc2d1bfe0d546e14411aeb60e24a368eba878b140429d83c486cb34941ab8d6c861710649bc425f9afa36ac1ae8e1e84575f144718348835f0c2c5138d30821726dc6f5836517f1023e4a08e3080eb578c1364025aca6023c1d28333004a0b04198808f00f20994b4e810b00ea090c0d785910d62261411f969b0ece5b9c36d825e835f01e4ab9881909ea586439c892d0266510a03ac0791c2206bc03a410b811e13e426b82d7004a0ccc198808f1c2201e408581af81521042085c025011e01d603c806984d6588a012c3330662023c03c80c301823edcb4e8e1105fa01a402082bf08f640044c489bb10321c94b0e87370e7e1d1421780752d3a384402080e900f209ac2f7846709ea1314012814f298e042c1d283b8821701e4135805d0cde042c3e24069866601a416640af8b2225e2034c3330662023c17e82e505c60b841d280792df209940348d55048501a603c80c1018606e414096f904d617bc1328fb72d3a184405781af2c320c3cc3a80690e72056c286851128ae) (q (ReplayFast.packedGroup 6 0x1c11588210f8613d41f0951f2e720d9626682fb03665fdc1b2422b859a25e41f382411dba009427788190bde08aa217ca031bd508ae066820904ca08ac216d8170a8a151c60c422b8a021654886849d21c500ae198842f059a25e4149847d000e090416884cb085a0d9c2d98501066a08ac01585190b56517424387b50fb63dfc989848b2639146695292952509121e9928147280510be19882411dba0b341d3847d0046121c21685010a321cd42d9842f0bd116cea0b93cd0916500228cc0250b661462346c4cd10a116ce2dc8c8900e910b621693a08b2b1f6450a806700c22132243c2cd12f20e9c066901329ee206410495e31a9511f601187670e321b640e49813208a1ec20e4c33300461d9c38c86d9059a0e9c0e4442fa96e1e9413643c99aa215045ec436988fa0da424e848686d311f45f693ca86cb098c136435b86ca0d6c1b083531ba9070e5d081c2857b2dac6538061156509de13b849109264dea13bd39b093a4dca011c27700460cc46b589c9173909de19982bd0046009412082fd05260da413b815d03120afc4e183c9085e28321e4c2770482062415f89c302ba009401182bd05260da417e83c9085f16544bb8330879309dc1208189057e270ca18802500460af4149868d06d109de0128023057a0a4c1b4824104ee0f241ce829487930afc17e861b073a10bc1e485b30b6f0cc4a2b89c88b674694805922902d22ff21e4d72108ee236c09192e8873b09f41984369a72a434c93a9375079256f215ec39d02ba0904011833b09421c7c01282fd0b660af45a687a306ca165426d8b2f167e0d5c598436586ca34ca15ec39d03120904011833b09421c7c14982bf06d20af22cad0fd234a4c0c9e2929920164c8404085b7066e026cb138b4e86d30bf4198882b26065034805932106d20cdc3408daa857b0e740c482bf0b66008c19d82bd0e3d0f9e80994f6857b50c40c482410942009430882bd0b2a135c4e492e90bd20f9a2cad0fd25321e441088594905735aca1a468d8c36009400382410662133417d951f0d1a1e4687e930325324c84a048337043e322a1b4d1a526064a64a06900b264261f419b87bb0fee0da21cec24100460cec250871f073a16cc3ec84db140916ce199861b00460cec38f824104ee0afc2d9817684ef090419882d11ad627248d2930325325034990827730f90e7612080230676128438f839d29f9128676e981309410cee61d833b27a211fca01471fa72a4e8424b93748b6732b417192e92e410e76011802504820bf41988d6b139243f494c839d0422087ca048595aa3e4baa252c5390a8e2f72250c34b069219ccb6841e78f2247fa011c0230b6650aca1881890c36001c1208333066213cc27c80fd01fe0afc26682fb0ac209b40ff8201005217ec00c8095126a33c2011c5b30046130412082fd03ce16541cecc9d177a2c7466f854701de1d8462596c303ea608cc498c6883cf008c0f385390662079c26082fd201600941208333073a011c166985104fe2d4cb9c865d187e09b21cec4f3066613e40128b5483cf584401180250482184417e83310942079c19984f309f210443ff8801105621ac5aa82930982011c3d882cd30a2118413f8b530b9a5ce432e826d017604cc1ce84a501de1cba252cc4717965ffa1cec4a5238e475c38f907e83cf128419885b3004600941208b63180603bc19984f309f2624c1d8839d074e0afc0f380a9187f04ccb57439d852661448e3920d2242475c83f839d01326052250c3312c2216cc01184c1004a0bf43f186d90e320ccc27984f92a1a1ce461f84a116ab0afc5aa88188943001c6b79851003226842e6951d0942127483a91d3042246fa61fc54718051f8e2968547187d16ce198837b09e61dac3598d948b2b2694c4442bd85fa2c746718cdf193a071c09387ff0fc60af44e18c8b0b660d5c2ca8ce0857b03a417e826f057e31a434483610579312e63d8b1d19be32740898144917722ec19846e7989614bc61f402389f213cc198802306661b9c0c480fd01fe0afc40c85612856186c003824104da07fc10085fb0052006404a974b19e3578c1fb46e7866213cc09180070046186c26683330482624c012861105fa58446d985cd2a3e5ce417d82bf04fe011c32e826d02661b9c6dd8db91a162ca467a8bcd19e25da26ddc43d1cb936e6313986b2d5d36ce27c8843804a0f82373cd8d1d25079e40c8123000e186c266837b04da075410082590032035c0dc893502b5008e3b5833109e61acc1bd85fd09f20ec419982930982001c12082fd20260d9c0f3818901fa50ac07f82bf1032270c3738023029e54143e146e786f609b40ff825b0bf600a43a680950dce0fcc42141e783ce2dd49e695bd254136beb7c9851052a60fa6d6c0610c5d35ee87092db04224a0a573cae708ae3af2656c2bf11b61ec262dc07b0f612d365a6981298630624a6f8fd68997404ca8244c38996130a5aad51f07c12d3676e94928f472d343d140e381c62d52614d09d2552086492742a1a13a0a848444c119ffa1c4c8094badb02659c4a494ba5985230c25c7d48f053d2d365a692a5053a4c925bfcb7f054230425bfd323053a4a7a4fac73f0e8a1d1c3c244d18c0227d2265c4cb09a1121e24393ba91b7236cb274b7182ee0a7a56fcd5308ae2a1a337c66f15bd210e16e884296bb) (ReplayFast.packedGroup 6 0xed607f83b5086916fe2df8814894b2f045db96a515dd0f2625283c8926b257c3cc492fa84a115c2298ab692472f0404c8a7a922f1a2465948dd857e271a1b4c01106d123060e8818729be280243ac577187121ae627871113e9214621a897884e309c42299520909b404c066820d2fb61f1a234c7070e1a1a5423447e39a4634b41aa8bd483872e843f181c290570d4c5d74821886610c405a98448f57248c3d546798cf2286240ac1ad034e06022b6cb851492112c5d4442f811a16e21e0c3c128510d762b6842f168e0cd41ae856c8f5f379c729836318291d26886821125e912b610f8213215909ee109906a829312b413d87490291111e7298e4f088e38aa256c749095a09ea3d5cb7b158610fc571408f811e1d323d3c0b10f4d1e8e964821121951e461a98bea8cf3114cbc1463f886e02c423a40f18e7203c2272c0dd0ee909a639b82688047008cb11802509ca0f7c01187130e1a15ec26b8a0689cb008c27296228b671a9c77f44e580461c3438380250b1e256c42183330e1a1c1c3899677000e1a5400c88a709f216040d2961d0661130ec308f0688d3229c00c43cf8ad209b21e6c9f509750f061e783c1079a438a21ac17f02fa06e21e9cd3f08ae2a0a1b5cb4d28ad0c0669c8d6117062cfa083ca3115022e0c544409b8026041a011c0230665023e453863e808f428c10990e2807f3c1c2dc95cb074d008e02385ef004610d4023808f007e0094120836b052611a40ae867907a61c8c85783010102114404d44698ab63b7414a97990cf10dae023808f04da001c01184350e221c2c30d80250662139412d8946811f011c21a803f00460094003824105fa0daca5284690e161c44460808e88d318442ae855b19123b7414a859b08d1023e291861b0e161c4405498750f0a130ca14808e808f011c21ac4350bde00fc01280070b660dac87586788b6710d42f7803f0046148c01282410c220bf42d9855b1dba0a54c0b8c0d1bbe38dc65d8db08cf338cc22b8ab2886b10d406685e9108514fe1bd8c708a57001c1b5c1cf018b179c0624277a1e208449724261972e61e201fc03f0bde14ac1308023004a090419884e504ee0dac1668ad50bf25be4c09866709ae50a44d78a0a84ef17bc2ae855b04ee3b7429f8ad50a321404251453f866217bc1d38d6b0f210dae17e836b098a26bca148ca9162632c45c18c9289cb0dec2f780070c361c2c38884cd128e313c13680330a0a2e546b782810cf21314bf58f130a1a26bc2a8854d09c914ae011803f03e20124130800704820cc4c2882e905ce14fc2958979074e547c066855b04123b746b595e30f2313142dc88752f6614049e3452b82fe14aa29fc1f10092313c465825b04d914ae0be871f0371098601f80230f46098429582cd09f215dc066833109ea0dec17287c30bfa5c82130c7a3007e008c012824104c21e4492542618bde130413082cd30a2236c875907b0a7e24bc10f881484c30cc427c84f512f2048c35985790aee1f0c066855b0412143428582608f4700fc01185b30aa613e2295c2bf02f705ec198436b857e0daa139ca150a3226ba01fc03f008f00941ef403f804a008c2958791059a10d4149833105a26144140827f008e11dc83d853f23aa0d9c180803f04e624ba023c025008e090427789f904da5d6432e4791800e09040bf817d01fe0cc41bd871f0372048c17389bf09e6572c13b8f068e3f179c2df826c886b14ac01185510aa613cc21a82cd14420cc221ac0070c361c4438582bf02fe05f407e80ff06620dec4a38123103206e42e384348c774ed420391848a57008c2d98025066218ec1669851050209fc0238007048214ac13685050cb914ae003852b13a6157231dc331004a090415f871f04da18ec1f0471f804a0f842f4951f2fee58722d9c0230c361c2c38885b304da001c1988947099a096c28282811ade1c9433c8819074e06ac2798f132d024faa2d9c0070152251c1984595898e138459b45198fb2138412f44cb800e102c38c442d800e10b223ec3ef05f510b638c8741122d0c0618085b50b564f520e4cabd08ae394a015c44b1bf1008e011802b2cb600ac01181c92b9254ac30f436997e208220e4c02b0312008c0e881c906d20afc8098c3086d300ac0c4802303a2061ca158025000e0744199833101fe17ec1f084f5103207fc3d741c9805654ac011402b804600940038241039200aca8f973906660cc415f827f008e197413681d311b900ae015833284ef32245c9826c80570724015802504ee0d9615f826f05fa0cc46d7827d192e33344738bb71996321c5f4838284ef072415f802b004600943b387a507c243ac6538b6b181a32e455941c9804a001c12081c90662547cb9c95c906c907260118241090e0724015829500560094c0b856704ed0ceebb284ae84ef270493a8ae126e908aeb028ce683cf151c2a28bc28057008c012824108fa00ac0f3822b169a0da419d422b857e32b46b589bc83cf079c5a68c5a83cf0afc656827f04fa0a043d894f109de17bc5f98501085a079a015c333059a11f4120802b09960da413b84a10fb20da4198825f0a0213841159411093a4f1a265c33b0e3e12843ec833104be1404270940904570dfc6b594f6805711f4015822b07cd121e1a587ab06910f9e2a285470a5a3112115c331048200ac23e8023004a)))) (q (q (ReplayFast.packedGroup 6 0xbda26ccd5b172513463b3854d1d810f8e41c916c80eb134463f8474807f136449a8b34807307641f1803f00ea02dc16482cf03a2042400382410e3e09b41be882500721d9c2a980f10ee9209616780ff019a404c4b395e911621d04b5c865c807f01d41f180b7059e00fc1644671a85650c44b28186807f03fc0e88109000e090438f826d0ce200fc300942f0c7a043a338cd9b0296566401444a58b261ab4ba343e380ea19c425280b72a9603fc00382412b5e0b2413683e310ee259cb2785932876033c78384750c7a2092338d013094a02dc03a954b01fa03fc120867104da591ca18942b000e052c01488a52b32259a452c2c904fa20a643b80ce904b209451346718482404c05b8ef9094a01d4003817d0aaa3b744b39013019a591c6af86290d662892252c2cf016f076405b84a500ea09b441495cb013619c2414c0b70cdd209600d820a816f01d405b9013094a509c7eb80cd000e090449f95e8894b0ae403a826d094a07440c895150ce311d421c8a84894b19bc15cc2b904e6129448191bc894b0ab415591cc857320a45a8926d057246ea05bc1d900ea54ac337826d016e01d44b695bb284e3f5c338837d2a961eac31e88cb132502de03a80b70aa6062205bc66f00ea09b400387ab016e18f4a13824104c62294252882491d31cdc4fa48cf96961154bba48a58c36062416a879d0e2213ccc0989f5097d20964e488ce8f8b552c1ee43e384fe0a041f1476da9c20a42370cb0918b20c8c62a44a59ad6523c484407584da01d4240d5e30f55108e4d18d43084626b2216d25f2b7a4caa1f1c0190a0a0804120865c86d7355492f4285927e0d3a139c2af05520ac49024075850a07641b5807b12da591cbed843100ea09cc414436b850a0d9c0ec82cf2a96540c1f0429b84ea115c289427384e627fa14cc2992bfd0a2648c8798850b0a24142876706d609b41be81d905920b3c06c82410536552c4bc95032a7a236c1f1895b1252421c6658bb714e20264493436b85120a6c43b428983b20a143b3800712da09b421694270482186c5d6848113ea0dac25d81ab034a06cc37094e10511120603d8829284e2eb43e2837d16ce20941af8b71094a208c00a80431b52120412d88b311d2080400c442d8f32578c56f807b085a1db404c8bdf08962f5a412cb6706be27e23b6c8fb1a7628c2216d16b222a126c8b1436b86d6517a142c76d050a0a6e0ec861b000e133412097c3003209b42828201114a0be2142c07b03b20a144b6829b12ae20a214dc96d050a09040ec84ef05350a163b6876707ae0f544b6807b03b201d4414824103b2186c00384cd06f609b4af1842d1196096c282828504c3421c130407580ea2a123b6c82503b21d9c16782c901b2552c1d3953d0e3226e451984570ed926e62a68475019d255e5618a58853701ec3cc8adf0536041c33484a108ae5e0a412c82500f62cb40ec826d2bc60b745428b8f0cd120960ec84ef0c360f5c41183d50026005403d8b2d0ece09b42c795e307f60b741d48a85053e23a412d9087172e2844412442d8996080421648eb91d626e494691c4904b292c53a8a6714f628bc53984630d4e255a3ecc7d919a6132459047d9898e34a23e5c09915a118de2a589bc83b32b8c0ec82410046552c0c485530c3e0ccc40a924b0c6e09b22b6c5d320ed0d96afd8a99153a0d5453141d983b20c061d0802282bf43dc0af9060835f1e6403d81af14060c042b6854906c6563c919429b95be1e64083856d0132445c22b8b8683b30ccc57181d900461f2cb2382412fb6187c06690132a9617fc925829b16b60cc214dc4ef059a10c441183d507ae001c17e8b2f06f60b941b288252dc21f64c1f829b172e28462208cbc8fb328445a48b030fb10e2e22b84411cf907663e58ae30482187c58e81d884e7115c2208e7d18460d8c6fa41d98f960334011861f2c8e2b8c120861105fa00942f4826d048a10e4aa5924b0c6e069c2be82dd0a4609cc1c591fd27064bf49cd81d924e52cbe00a804518852c7676e959d0ab6068c2be4b03925e10fc22b8b8315411f2e57187670482008caa58823059a00543e580f10e3254f4c28826d1403280413147cb8046552c58196550f952c0e5718767288e06a4385895b10412bee6cc9297090647323e5c0070f9609b257cc6390861052e0a5809495cf0dec17285fc95c72b8c13648eba3fa23ac9394ae38666090456c833130a22e4c3d54ad9aa96008a3e5c7cb0661208601283e4873f10e4410429b873e13bc14d4a61925e1354508ca1108ae110473d4a1195d210fc563492f925e115c2208e66925f2b6421f8ac09123120c24d93928f97186c26698511ade2df2362d62f125d15b65ed8af117062f4a1c5ca610ada0e2c36286d11422386c556844b1bed15b62b684e11cfe10fc75f46c59b7e375c2258a9a8717138434086c50716224451b8b4f0f521f2a530ca6109c228b457c844b160529865308c4d08963092562c44f0876114456246738ce612da570cae708a611545754ad58f4e10da561c2b9056e444420c91be956f1d6431745958b2a1e62506c6a702265b32464ce330bb238d20c0c8c90301282e0d39446940b1d9c3d249b7936e0822501c7992e260c02083c107150d28060d3858085bb0b7456884411cb927e65d28afa937f131c51f49bd8a6a3ada4afd665199d) (ReplayFast.packedGroup 6 0x26f612181630b3d26ee3b286588f7316c43dc49b990f606e2338c0070ce1241e96a923f054a4ad2440c8810d7e1af4954464b8e26265a1e7c64b09320f3a325d281090646fa30bc7650e0e185c325890718e520c634283a08e8b1d14418485784d601e241ec1c709aa1a941918efe89a704542699866906313bc1d58a0b086d065e35286cf08c6585c4188833107a215c0cb94ce9367018437347458e721d142778a9492ef392c8058de691ab3c0c03d430bacfe16a415b830a81072354041964b12af009468848d58106592c135836710765ce401185c31013264cbbb88ca8107592c4d9808310120bf4135837f2b920d9c41d97390b8626845034809810609ac4d980c1000e0dfc1b38c0130ea1aac25bc26b0e5e0c7cb5740839366592c06180c100fe24b44bb80832aea0bf4135837f2b92059cb3085e92e723004a3f83fb12ae170c25b88090372247c3a688d50e1e52c2041c92d00fe0bf413582452bc6321404186f12b9221dcb9c951f021e23524bbc2652c9626cc16b89b9137625dc43b49bbaaea0bf4b25961910ee1cdc6b582f502ee2bca4dcd6612c9601fc496826b2b9251fc0b380c30182035c23d8093048526ce13583db0bdd26b65f494ae934309ac41388cb06f63be45964965919628124abc0df0fc110c62188437036601d24a7c03121f124fe30e8022927700cc180493585d2081a02cc059025d24c6bfa8c1689871094261492789f243fa432c1cf030e03f407f886491c7238c88f8c7891c747f48ba816b272923262998e91185505960e7816491670f8427c487b896624c21a2c8b3068a1d3243ac37f0d35219650b8434909f397421e8e92864f2cac19347e3a4e2101493c47918db61d9c38b436986d22d4a37dc7e30df60d7c3c844cdb09a1332421c87b2dbd10be688842f019d20a610e821b21c5204eb8698651191191e323945e89bf137ca54448ba65e4ce4245932a9023420c10f91ca850b001c14247e99dce3f2a3ecc26b0bdd1f169a1862123e1067e0cf89ac8f1f23a425f4775af46311a391cc1508a6304a37dd7c717f10a86150829d056e42da33cc26b0cf11bde10792de876f04ac39182b1076d1bc628889f28cf352b413846738b6a5212081c103149d14a62fa85288c7730542a58e528c6f35244e64605800e1bbca709567019a0e420f6c1ed2fe231b22f5c6f10291177e53c861314f915d62ce96b28ad3195c302430b93c60c2a261c4c322f11416409878e86170c2c8bd44cd93da439208ecd6b02390f8e1f1912c8987416410c91408913571457a447f89124cfa206c8e90ce63242204c7d91b4d0a1e0108287047d0f3e23f91c287931d4437d43c58ea21b9a1b4c637078904fe0e5813f017d0d6e1a486f111c509865ba95f5142507660ec8acf0882396a0ecc43d08aa2afa083d0732402087c8de40b7a7364e3424791fc806700cc00380b706660cc41bd85eb079d02de019800703b2195430c864d0ca602dc198837b099a041caa5840c820f00cc0ec8653108502de1998032807327141674033816e194c01c836710761c1c38685c3006502de08380b70482001c130954b10460b1c00a866d29621874383846904da15a42828263052206b43f54261820e098432a861d0c9a265c1bd835190ee5dda130c107016e090400396230e26186c38684690d2a0984136850514010986b1186950e1a1c1c13084f30d090986003839111d200ce019826c835f033c2ef821d136618ea0cfc9bb220a087484b4107816e0b3c16480d9000e552c01c86190c9a0f84a8d83f500822b545f283fb105102de08380b7035e195430e864d0ca61a644a7819f03525dc41188583310d06be08380b719563ec4386857b04da0df405b8fb10e0e1c344ad8cab12da041c12087c5031206bc34d866d298a19e498241af995625b401f83c926b5041e05b835112da02dc0d78107048232ac7d8869b0e1a1c1c136837d12b60624335866d298a1bdc982825b0c7a130c20483d704c106be05b835112da06ba1a8c61d0d3d06be05b8cab1f6209b4383870d06fa256c34d826d06fa1c3433588b904b618f4261840907ae421c5a241078d96552c03d809b17c61a7ca1d847512da102205bc0b70ca6041c342408d811a3002083c0b70ca625b449382b90f32130430e835b09de041c3ba8351152206bc4f4933307ae159a1a8c0b70ca60904133864d0caa25b449382b909820d6c27787990c3a041c3ba83510af20da42ad8edd029227444f495730b920f5c1fa8875019d0da630e92e32a2a59bc23a80cf07ae208c1b4908686b702dc30c80070caa194c326896d124e0ae43cc84c10c3a184427987e911d258cc0e683891006213c1ad8189102215d4514933286b7148c432857506b5249eaa5906907c11bde33686f7120d240e0229852902301ec15c83c886b72a3459c81c51ada34cc692835b102109c687382708b7f001c2df46378a8218da234c1e108d123f6a218c5083df053c0f748a58836307a396ca1f17351abe1918b82896f1abc25b46398c722682381c1e511f904d61888134872b06ac1ca42df871a0b7a373c4d52bf914de381872c8a530a7429b451985fa24ea1e2c529078a1b9a14ac2b92936509a0b7c519052905b6412816f02da445241cc5fb030d20968f2933302d645623bacc6f18ce317cb8897dc8e3f0d8499c45539b36)) (q (ReplayFast.packedGroup 6 0x9d43a9896d001e001c01480c3018222243f896390d420bd4137833d2c4252541128c070296384a1e4c6d104d609d43a981df05fa21dc3e6831f15ae0d5c5cc86270aca0f2444488930fe258e440286a1070e0bd40c695888793077c18f80c300de0f2429189cf160a152457943c984d609d41ab868a83bf21dc4b6807105fa003c037800700525f1411e83c919d2323c1328ca104d609d43a98b21038e0d5c1c387fb0fe21b4417e88770f9a334c2b280c301821b8431396390d420bd4137833d135a52541128bc119b6052e0a589cf0a9e0fcc0ef8606879301c417e887712da003c0378007005208f43e6826b04ea030c3ac86a91932328c2b286a504ca5f143708c810c4e1b44b1c88691112184c3be8649142a1aec4e7852307911df636887592c7221a444486490d761bf2354c26b04ea1d6403882fd10ee25b4007806f000e00a411e87cd06462c642b286a503632c8c4b6826b04ea21dc06182652f8a1b840d88b0f0c4e58e43fd88890f0e2bbc4e785230d1508f6003896d10ee0bf411e85990d5108f64b6887704d609d411e853f140a114c303423d848601c417e887712da003c03780290152020c11e8950894b0a0425244b7896e2fd23adc217043a491231fc3d112d516be39f8737114e24d22c3c769288e06a40d28007098a1864462448d95661154718442b8c7e3c1a200c91b10450eee4bc9570831f10fc58a402fa4ba161c95c802f264e063c85b83d10096455c05e81e8831f12342c392b9005e4c9c2de925d042616ac98b804f0776063c7de925d006e455a0c7c18f004a509a0c7c02f264e42dc1e8925d0176161c95c802f264e60d485b402f831e4c54aa591e3005e100485b80832c964c5424c94492645100601791e308024c6c0c793150742208c1ea8013002a4c8c24a8483264a34ac98f44018856100498a442b8b0e4ae4025925d0422478c1d083b107aa4c5c21593230f02206a0c7c41922ad00be2c392b9262e013c92e91e3007600bc2d790b704220ef40c787bd0efe01ac05e9156831f497432993290b62063a2d7c02f0ca64ca4b2585ae87670ef478f402fa62e0ecc98a875b262e592c85b83bd0b0e4ae402791e324ba597c991802f0ef61df43b787b708563f0c3f4931b085216c4ae493292c8e0fdc3288bf48fd349740c7c18f23c51d6e2c392b924ba0844b2590b687670ecc92e829f2b79123624693290e5b00cc03c45878b0e4c9c3ad90b724ba009498482c9284e08743968b0a8eb71d6c2c3932724ba4c5c81687b50ede16142258ee88eb7161c993925d0eb64c2410e85ab22ae4c5cb4387b70ee20eec35b475b8b0e4c9c92e93170d56009485b46ab8b56087c81683bf10c119fe2d58861031d19e62d5821f077e01344a745878b0e455a2d7c4172629161e2e2841f10764ca20c0c64f15a904064668101035606022a8c0832891123620f915681ef0db407b446585320f3e43c978f23ed0f1e04d951486db0c9c4b6431d93b20db450d831c86db1e641918d30864f161c01ec03d058d03de16a83511a2100f633c952b06a2154401e80f705aa090ca6d942c81ef288443b403d8cf2161c01e82cf0cf60d4416a829530921544c0982932a560574193887715e6515c23289c9082e0b54bde945d0f761fdc2a882950dd205749e3937324164eec10e836d01961d6c07b8463107a336a193c327078e135c4e486ab07622424ade899d25790f1e19391ef26624d049a997bd0cc6032ca29403d8cf21544c098587052a0d4414982d52a5605741e785af237649849319269091a032c01e83b1078e13e493243cf8cf215442c382d52a5621dc5799813079e288457f448da376498424692628cf306242c3c3510b0e1c7416195ad28620bdc16a88771445161e16a8351125a536c12143518b0e0d4430e952b2d3a01e406081ef08ea10cc1384587aa5618741a886c52a560d440e7867886a300cc1a8816509cb073c038806f00090d4601981cf0c3a0b54011861b000e161c020806f048203044e785fb2b5e209c388867f01520b2429f835109c919fe0c0896d2eed161e16a829507c10b56aa582d5074200ccb2e816485ab552c33f80070312205441182430026005402194db0b0e0b543f448cb8f1e13ca16ac1650f3a0b5414a952b09e62bf425f868f0f551fa641183a100860a541f245878f8e10e42c397970cda577233fd54b0e3a090ca6d97cf052a54ac40a867f05721f1c4dd87ab004a059233fd7cf0486205438e94db052a54ac3e389bb0f56040c0b28025059d07360e683888ac31cdc47f44b99da2150a14ac4b90ac20a5412189c5190a09b22b0c4b90bd2170c2f7837f13ea2714a9581ef010654141ef80830cfe13ca14ac4b90bd2170c2f783b12e720dfcae489f5138a001c49f803303de54142b0870b104e232c38889a1128e3be414a80031eca1fa4ade45618ac217ba4fac1892cb2205416a89c50972001c2f497390b86232cae4837f18020fdc49649f3806617ba4f6c70f0e12256a4e2d64b097254ac4e28481890209b24e6c70f0e1222e463949c5aa96059225cc0072a561d9430e949f139a1674a8989c513da208cb2a879d048600540b18afd097236224f6c7650c3a527c4de49e3839602fa4e6c26b2a5627347a149d18dae56aa4e6c631138a18743b2949f102a090c0b187c6938b18743b2949f2a96) (q (ReplayFast.packedGroup 6 0x476a08dc11b2cba421208dd237239a449c08d902d0f6e1dc43de877f0f6a1dbc2d58221005a217c90b411ba39a16ac90b83bf023500c642480312472194ca8f4031aa3e171410382e1005e0b44ab8801d126a078408190851eba193c32b88b5239a0a7c01885b128ba1ed43ed82791a8e489a098c5692b91046e10f804d0062253c0f59485033a1aac0e287b50eb259b4c204103ac9604069098419224d012e1e885ab0062086402581e9203e1edc22b855e81cf06b40d381828183540c048c0c1012201e406fc0330485024612080912a9601fa060c0912a9609ac03f80912856001c07b884d012200140e78187029e5a74aa583fe8123552c003817d02fe024425c80051f6e5a7423d800b014b1064001409184d601e41fa854306fa0de401980f704862f3c11f4081800a00ca038c60b26724ccc379933680df44dc8aa9179028e467a027d3c127ae123c90840359336267a014c60708a609d2002c02500e2208c014800522ba00a40028419267500a606f80a5000a020c05d8029227e4b0c91e85ab04824aec95680350102218caa591ce806b106495e402981be00a4052800500de01c4041805d076200d41a0912b22a609ac120800722b245341ad8337053a32345878c8118ba18540e38127058e1ffc07495d4806b00a40028083076200d4983804f24a900d606f8241000a020c1d8803524a2013c97d4035800a020c1d88035266a497c027c0e7023500d6027838d01760cdc01a80c1000e00a4000806f00e209941ad8c5306ee0242060c07101be00a4052800705e61844002806f00ba001c135826506b603040808cef164a33ac0e3813b024d04060f982491aea2d040e3986b0bb235e2060ccf303e635da01ac081006a03240b481dd0f050246002805d04d60ec46468c53161e32041238615038e049c3ff88030f360684098816101d213945d740298762020c00280a501be079406180c100de01c413581010682459c895915d1e2e44fc2dd80dd005204f44c980cf22b61804048882722d60a5c3b787c1291607ec25482d1115904061d88005014a040420c80710206208c95e9261023700dc10985e28203001403880830201040e00280710106039c080c8231141039e03880050206106405281010426039a081c8231105040641192bc81cf01c4002841901ce020c02e83b10b7a040440d876f0ef21efc42e81fb0d4e040c2609640820700141d881030ba65a1c44183d724c9040e1358b1f0bc2169c64f81c71dfd04061358fc3291610fc2548b1f2d62254c64f40e790464cea06fc00500e2208c68840a581be01bc06190fb0182099421b95730b92164c2c8963d2c7e078400280710762039c12180a506b6517c49b8a5b023604f408084e50296054437c842d020625940a441518b2235a4aa2414ba60a11946b485ea820709ac081413d80e2208a052c1e101ba02946c5872081cf01c441180c304ca58f4038806f018258fc00280e7014a033a073c083018609941ee963d00e255cc2e4806f0a0e58fc07380df21f6030421b81e10aa604f416584f3130a1d9c41a8d36827b030c132957301be020c1ee806f21f601c40f0963d0b92154c283963f01ce030421b84f3121620e42a78b0681bf030c132963d03c201c4060963f00de55cca4481b907de024c120800512e102960f080dd05da23d4014408facfe0874507400f837a5d32002c00504d609d4060800712da21dc17e8265094a300421f8a96800b01c403780c10186003c003896d04d609d443b966105fa023c588800516321acca2f81230a0e09bc0dc8897027a17ec58d8aef0da60d543c387f3067d0016132808f16421a942b2826b04ea1d64588807100de03040618005001e07c4003896d10ee0bf425286e12ae617246008507162a06c4a7183270fa22bbc3fd8786811f01c403780c101860014007837303e2001c4b6826b04ea21dcb3082fd01be32843ac8265094a1b84ab985910b9230042838c95014a538c3e9883301ce326426a86a5022a585c4ca84610d9a1b44369808f1946326c193876702a604145d886070a465a5a073d70f0c8d037e038806f0182030c002800f06e6001c135827510ee0bf4191876101be04f40d581530bf6336c5e085630da60d543c387fb0fe20cfc13782f70d421ac442a95730c4a578c65f40df838e0c8c06080c32cc206e4086826b04ea1d84038806f0182030c002800f03e2001c4b6887705fa099425286e1180232fca7187d70fa23e1c3fd8141070e2f041ab80f719d1003e00780df191e32041918b0e81bf001c4b688772cc205540dc97c507dd003e003896d10ee59840a5827d001e00a406b80df02a2039a007c96d2f8a21da002c00712da21dc17e806f00e2003c01497c503be00140a5c14b063e0c946d5414b96ae0c845a7400583be01c417e887712da003c0378007005208f43e6826b04ea0dcc00287590bb20c941908be700022d8436886a502962bcc5b386811f89052e19083250c4a189c54b8b2708720fcc26c400583be08f40fb826504d609d43a981df10ee25b403882fd001e01bc00380292f8a08f43e680c3094a0f247068cf70c4e052c12f8005139e53dc2918af30c26114c303854f1c26118c44a875b300221020a5c26b04ea0f2467b862700e201bc061814b0d16148c2a589cf180d052e17e88770f9a38342b286d104d6) (ReplayFast.packedGroup 6 0x2242288a7e86430c8462b412788a6341a044c58f04d609942de8b29063e342409387ff10fa1d842e48d070bc2342c2ec97a50112341467685e32dda33ea2f1c26504d6113c68445e184ca342c1328b2904d6342427484d519f634143a2843f1a011726135826508a63422236cb8b08da30b22dec26518ad07fe0ff805a8633354c83e8e98826f019c18c81368b4f0d64515458f84ca33d22b7cee9009a43b22b4c4ef2c3115963ae86c3038109e6ad685cb04f10ebe3cc8b0b18be20f463341ed875e07b21a0c10d037100d60128d19006a1064179c2f3068100d601a899e820706b4378947f0b32300201ac0350205158e2b1820f043a4bca179c2f3041e08748a44563a54e085c92642f3a26e085c894408f811e3442001c00305e509e600182788abf000cb784131800604c2200c0030801154e00189cc8a87000c30b4529800627b2283c0031af9140e00188648863000c21844fb800621ea1a2c0030689139600189ee80eb000c03a44d98006256a25ec003136d12e60018850896f000c4354435800610d20f9c00303e512ae0018d968953000c4a6448f80061c82244c0030a8511ee0018d1c81bb000c06e446b8006313a232c0030c11111e00187848887000c4cb443d8006258a208c00312910ffe001880a87db000c46343d1800622fa1e4c00311710f1e00188b68787000c45a43bd800611ea1dac0031109035e00180d68767000c3a641b9800606e21cdc2552ef90e5612d8dce86fb000c4dc437b80061d9436c88b686ef074c3b5408b8006022c11f4309838e0c220bed845026503f613584b681732f9443b40958006025440a879d0caa193413580330c32001c21b82712b960744a6389fd016b1e3c27a409586f219543268267048209ac0198619016a000c1d18007086e09c4ae58a9103a2531c1fb817d086a13d404a83b502460ccc4a48214816b000c135803307460de432a864d04ce090430e8619000e50ac29180fd04e20ddc05a80b11362155476e88c309f2135c05c833312da4cc45bf96810736318a07ec003034e06ccae580750caa511c135803307460de432682670c32001c27a88e9017203f440584be8173069c13583c71f6a0ccc05c839f04290de6135872c86ef000c32a864d0c950dd6135832780660e82138c56f04e104669db961502310bde34a839083c307843368f8b07221c1c38688a685a72d2422b8364854b125c24c8030850f0ad401d874283d7195c3278653184e10dc0d6824303d61c020cec6312bc6320a01bc0372406107c88b4107800e0e4411f86df050d00de0ce9201237a0a94839902d0f6e1dc43de877f0f6a1dbc08385ab222e00dc42f91fa854b0a94b2e91f8854b106488b419da22e067420c91f8833b194cb2582a5237a41cc88b91fb017a067402680310ce6547c4f2419d8ca610740ce8366854b592c83983bd23f508c617b8032836f38143098e00836b220456e9264835318f41364151b03e60aa052c6bb0061021630188de809724c4b0386ed1601000e00183a10096594cb308f168097021402e858f010a02f4042805d294a012c00181b50e961cf43a380330cb20f5411884bd0955021600180851db200141ec80a500662642042c1b70e9610dc001873d080e02140a881a907aa1ad400198570b7106a602581b50e8e0c9c118415180060f5c1ec8830814b001476840858e96000c39e837d1de600141ec80810c45012e39e81a9288e000c1eb804b294a00ca025c73d000606a4a2383d50e9619641eb858e80931324758400b82a251e424440038016000c02480a51e1a012c79a40038006021420c8ed8810b000cb30802508323c5a005cfc700920de41bd80a500163cf478c80851e2a0a94b298f1705920b4c1f68d171a2a0d5c14a8d1e86db1c2438788a686b7020c4cf841906810cfe02a9001000a546219ec26b163d0cdebe789ba845708ac6594327897a27220e0c1c11de901ce0028072860729b42208ca485ef09ac011411ba6020f4408d42f385ce2522165d57107c10aee1128edc852f1f443f2945884f30e4420585fd0e35097e438889a8493107c037d13703be106c8d6806f233e091e4118013002a34aa037d54b2246077c12391b31046010c8328461007616c48c5804d0766459c8bc967722aa01bc1248335186a4542123d54b224600ec20d91ad0b620aec123848f09f63e9c3de87bb0f2621c4a2d8f230d2109262d88528848f1fd41ba41df883e263202cc74700b1007e00f81de83071d9c0c1423d80ae1dca11bc2fd06d908860418078843310242354213aa9e10420fbc007046d07ce181894c83d7001c45741e992b223120f2c4ef0729077e0088ad48363001c46841a188ae110471440ab8a0602acb0b419d8e2647fa0c1c6d92fa905fe30e824e82db18c413580331e8502361fe808d07ed058642784531b1905563ba8453087a308a0a9c7590ea639520a8c1bd037e070451b414b93d6551a0a3c16d104a45940b491f0827b5d84585413b888e110c73e84591cf1046e84083c320e9040e37b928682030d94a7e845b06b900c6080811b020642141d083b1242e013409d813d0062476c8e69127017a60943bd87c103f60b44aef979e827b449c08d83a1242e04ec0819085239a01341d880bd05725e7a09dc11b0206421409d91f70436473209dc11b020642148e682110062))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac43568536839b1d8c5868853100a15c40e641ff824607fa3adc75b04d6114c672475b88aa29ea3a6c44f19611d2e58f8a7900c632ba3a3c06714891bc6378909118c10f9e1f388c91865092ea5783632b7e092a3a1c005015a5fdcaae473d829a09f444c418d9892063446b472daa960b1a395c4ef0c791c4603584990a3d1c2e28f82b5266d0ac615982b123951bfeb5e8cf916760c5c5d346df839607145b242e781be17b212ec2e704ba06e235cc5e507210d2e4908a1d2422126c9eb423b84760d2a348c64f07791596350868f0b9a1592310c0052959182eab898450cb113dea6884f700d5163e45286df235d14fe27c806a89b31d5c4708bee89a31d44b6e86fe896f61ec21b44b3859a0cca224cc3710ed0e3602a807286fb0144039412d825a24321b6c8330b1d01de1b6898480e701cc03b43278e0e182a156c03304d62b620d4c04b000e25b429f88770095021e388804b0e161c4c002826b010e13641f04087aa963602025c7110e161c4c19381a90176090407b804b000a0f84aa5882304ca1e5415c8011059e178ca708691010d012e0d4837d30ea0df403581a901ee0ab419380070c360e34389980929a2012c25b88f706be246472884531c9903b622480ec86fb0e840d480f7064e001c30d838d0e2613e426881d309ea22840678075096e204c259837c835300cc31084f9006618841d080cf000e186c1c687110e161c4c26884f51e0e06a4223462181ee00cc1568327071a1c4c120806b0a460e84310866994b21ae44504621957639446f48c171c6a1d8404c979d125212846db452b89f2135c035438d8e161c4ca8943278ca60c9a1bec07b0cd10c9e388870b09b10ab6388870b07620df41d883a126990aae34f97130061077615682ab006101ae8b181dd21820c9ca3b806b074a51aa193c1dd21820c9cb259340864f0e644da81dd0a5643020eec05d22c600b4a35406b8e5600ca016d163005a0c9ca37402da2c651ac86080bb24ca00b43ec862126b900b69329163005a02ec1d8872d083e4d2c9af838d009a0904035979f25f24cc43bd8293056a077428f80c72bc11cb6002872b04d6547c604472ba6ba499400290c1017618862c2934a88ff1f14310847e8e4328f45c6844b16f11be6596832d0a3d1bde03d80368de71d743ab8ebe8de35fe453241279a3259541d881268ddb11442278aea8dc31b8407d83eb9bba110454f40fb8dda2ac455a8abd14a603ec1f58363083e51f2376c441181638943e48e2a8dc3114421d8ac715422b0451d8ac91dc2295236fc8a51201146e3d6851a8d9b1ce42c046c39aa634d459d86af1ab91ad60ef94148d5310fc02940dd859e0b3406e82e305211a4684383588d172e7c6718545198d19ce15a82b70061192e53b8aa88b97172c00c413d806e60fc09e463d8c7a00ca324c7670e2615ea31ec63d000a0f92323d0a7031e03bc65a843f1991063e0c78b1e8c7b18f4b0c80328c7b194c3b383668c4b5ed4311c4770599185e5308185830a2e042208a448c2b2be461385e88c23578c4af46099cc22e142708e7e8a3f445428f90710c12185228fc6150a3e479c1d091e50482185c28f91e70c2247cc329805d07aa00cc3ca8165080e47acb23987529c2114c20e8a1925b247c230bc51f23ce18448f9865300ba09048f2840723d6591c1d082d5083a00cc8f8879525b25384bc14615883e47d2308c0bd237616148f4460b8e1a0eca304c081074a147c8f3452b81061cb228fc4192229145e295900682f3152c0bc94ae8893145c28f8af683e7110402941eb87720e94874408f85fa21dc0f987cd011e154410a83d509e9023e32b82fd298e07cc43b87cd04d6099c30482210bca07ac04786070a261124029460985fa07cc4b682370c9e195c22182152a960b3a0f9c65703e6531c30388771ad60674135851308922a5c02941f38cae25b443b85c504ce082408f801d047a193c11b81f308860bf416741f3800e10d40f98a913105180e08a96f48c031c2438783b28bfb1d74274862e8bf74b1c9b54217842e493a28fc0ef01ea2cca28bc0ef01e62f52029ccb5192a32fc58a86af196d014602880530971103688891cb082647021ffc599081907ce0f984a907fe147c25885168bd71304b0c4359926617ac5d88359190117ae1af882a8bc7229c10445e1898235aa0cbc66d0d360b0407b40018002065a2e4c0012c71163e00087a08a5700043bb448f8d3e54ac27c448d891a11342288ace82171cac4e1810a877b0f241c8437d878e17b2179c50d06f906be019823b0485023e0478551035e144c22a8606835f531c3b4826c811f123c002969d1f6e020c00381cf05fa023c1d281af0c0250bc1de947a811f123c04182fd011e0bcc20f8562811f123c002808305fa3fb4021808e891f14ac18d43219162123a0cdd0c7083e415a05bc037112202da0b5c41f080a463a093c3a121d5039e1ea819d07b6085205fccf50642163c685808914fe072c3ae80bf1a0e2ca462b838900c21ffc3cd956f1a0a1d142208d00817f1f3c5948d0b0eba022453f81cb0642049c62b954f2016545c0308dad10061124291819b01d21e2c68080bf02d652cc0738bcc86430c8467a45bd8cf620f2190c3211a15049e6848b29024e342c2c7808914fe16f468087451a0a33fc62b45bd8112112c53f458f99f6) (ReplayFast.packedGroup 6 0xbee17d8c7d03de337c1b6822b2a56339c34081d3067a001c1938c8d2e86053413e87350e821b941a48cd90cc233442f38346864f07bc66f836d045654ac6738681067a09d40e386d106ae00341c742fb83de337c1b6822b2a56339c340833d09c209d40e385b284570cf40f78cdf06da13843ae8275177e140c0778767001a07d44438c6b191a02a436d83b30a6e31f4198822b111907be13a82fb0a7614f429281ee85f70e5c19e42ad86ae587a145c141049507be6738bbf03de3362141c1c706763bd2134c3b121d601e40b2d0eb004a02be9a6887721d60ee4028816507625a741ca813304ca02bcab9416587720ec44be41558a5211c20a4c01f0065051e0a3845b08ba2e8a0a3ca4508b2290a09ec41f22d5021e2d8908a80d3007c1d0402d8c6e32240a8402392ce0a2a00fc155003e0014003802d2a96008c12082650f2a5fdc0b288230022004c00a8069010e1c34383861b29c2178c0a389dd210e1474006835908ea45dc203938480d301a4016c01f000a09ac0aa802d04ca008c06682412a96208c0b282b9059e00443ca8209050a052409e4155804600141f0402d805a007c04380f1026500b630d8023000a00b41fd801310460f82016c01f010e00143ca952d004628141a8826b0386067c5fa401f800a007c011824104d600b4b2382ad07ca5ea430f90130bfe1e540b2834f12220ccc19882cd04fe2b9c3b5872b0aee5c640aa82319d220f9a0aac26b16a628543238036805b0014118801f2fee008caa5861b000e2444199833112ba1c9405482e50b95007e00f861b000e1c4c50287070e1a008c00283e5005a0cca0a3c0070e26001433588231a1a004c00a879507f654b457e402d8152111c279401f84d63044b2b869f058a00140b29647000e090434b898505065ea4bfb826511e611941988725003e12f2011c02d04d6008c0a38007005a09ac002836706fe17a468683310b8611ac502951f06a20f546b597f713920bec15f88e302a9051e199802d86ce186c043826b2e7209a40438a05052a001429983270a720ae44b687990956051c27383d5005914e614a807b0a670014120826b06ce021c054861b000e09a419382cf059203641bf951f2fee1e544ee876c84d3001c39b85c3077a09a21b3c26b06cd14b64e4806a89c709ac27144e795e2139c5ee452796ba087410d906480df01bc8d842db81b2578214cc311141908ae33d82198e2e012c38c41dd83ba0a620bfc749185104162dd85ab05b50036082800d2a5605fc6638527198a07bc22a8a7082ff0414006952b0a4614e42968cd706a203dca4e980306650036082800d0d1608ac299854514fa05fc2288cb282ff59bc67382190e8a05fa299c22b020a1a2c0068a712cde3102115c22b199a14b466e422b8a8a14cc662417f887e3302006c68b04d60414291800d02fe15146648813087e00140f3cc89196905fe135822b2cb613bc10c400d86da09ac00685450112332458b8c9715e6189c309971e801b148c1358105199a339c5918ca30a5a33740068cd5089e412c659400d801a03a40c84105820a079c5db854b199904164d2855f0a8e331c29187670f4a157c2a3810514e2114465341058a6a151c2918cc5162e001c36c8767305213042778cc306da04540bf8cb50752160464b83f10346069c3ae9729020a0dc4632846108ee0bdcb0b94f50aea20dc6438cc9100a1e1a0bfc43f02fe33222afcbb7134a2ef43b3852306da157c5d9857b15de13bc5dc86af1761157e4d28bbd176e14b45dd8835149611740bf8bbe86b30d6450a82cf058e1a54148451990ee0cc4035450384d60cf464f8bbf2ece339a27fc005002e5fdc4ee44fbab921a32278c8ef02c51236121809500450f3eafb851900d5016602c848c8357132430140038356000a0d0c451034107760ee83ce84771b8c11d43778ec21bca00fc26b06ed007600e801e89572024688449f898216da000c52f0001123668184aa88df158c43744498a0651ea1b8c5931801072637681c8842f17ec1b8821d042d014668c808100f2030c13580250aa211bc02e84c1091a03a4020833f00a200d41b6849f089221dc39b86b312c1127e9a68b13195e2adc649448d85720b3c690896d1141014602894ea88df11bc1bc9622890b1234918920f090a488a246d3bf093e30f216dc21d2cc60b6a237c7130e1a0204a9f8078829f12342b88271026615c4291857309fe123438a81ef029e073c5fb826b0e8259ac27d901308de13c45b644fb839e09c4056855f0a462fdc27d8b9c8e2b123413585710a821134391448d8ae214e424645758eca187438a44ff889a11542298527156a09ac722437193324aa21b6c36d19ca1d341b68ce50eb6338422b843f14f632fc0e9862086db32843ad8ce1127a09ac3b48a7b06da2f04a958ce906e22e241b0814d0f32559c6de844108a232fc658863100661ae432c437184d629ec0e5875b19c254ac6748757070e200c3fc876903a25544ac98ccb19b6148c3678c490eb633842208451080a32fc65884ff0e8a118c669436d86da33a42a5826b02ba248c65083630eae29ecb9588030f52332cb858b2086db32841b8826b14f6072c30e826b14f61d6c670893d088211441338cbf1962332c62c8745306615d40508cd308122c841e181150d425ff42a68cdb02860db43014537b126)) (q (ReplayFast.packedGroup 6 0x2d42f685c5014502d600380c5016a02fc07280eb0aba155c384870f0a1218d41e383bd05ee18c443a40eb816a0a545e78985000e0c9c0aa40bf81ca510c05f80de816b03ac23885e501d6001c05a40eb800e03ac2a1859d13ed03ae06280bf0901031606280e5817e0f54019892c818b001c1ed83d5029203142bc81550206179413384e50516303c12140c587aa01fa05fc0bf04d603140aa8a04818b09ac23840bf803e09ac1ea951f02aa02fc19982c1117502fe1358029144502d65e78326815325b427b40a38aa202861d08214811b0ec41d08653011a1d9436e89bc813f15e40ea408d8762193c00397ef1dca1d941de837b011a0ec41d0859e812f05041b9832500c21d440df86a5022a1354ab78faf103e1b9c28b87970bba17442ea867d013e028c3f885c905be17dcaca400f801e0284700400f9c022e3404b8d53062a003c054801f016a54ac18c869f066604f49b640b58152003c0e7862102c1025e00781cf0152001400380c4801f02d47008c2f001e3a1404b80bf1d26346c39d40bf815200145c698751d323a6c26a86a506c608b42e683e4812f13045c6800f1d0a30bc0de80a9003e025c74c80bf1d3620d474680e506aa37142de879081cb02a474c86a50eba13045c68115000a02241c284fd1912397205fcb8d04a2354c352875d022a06f405483b10176152cb6283632d861ffcac1822d05b203a407588330fce21f433d81190fda12bc6c886ab30a248fa04bc4f3001f30bc0078e930a82306c00780a90e860582007cc2f015213bc05f874530ea148c2ad8e5d1d360d8c5c681bd1d32279c40187a9012e1fec3e887ff0fce0224315837713e23e14a71822503e204046e288870b4e26b400785c901d60392080ce99171a255413793b71b222f1c3e640a981523a6c7008757171a071c05a8e33011207141c480670ffe1fec3cd887d0fe2134c7428e992de6204c32d813904461b246c8810d032607c4350898f1032371413782ac816b040470040a9971a380405a8137015238cc21d81331cb904de7198e01032a30bc6a9844d1d2604dc3b385ea826f0d7c5c681c707021ffc3cd813703890656a95844d1d2505d603d894b0a3d04fe19281c4817f13bc18740a1838a2e34568829901423a4cb51951681430a640ba8c2f15a2018418f81cb2a563a6c3ab83890ffe200c3cd87f9027211042608e5d027e065405080bf2a563a6c0e886670afa10e4746852307d255a209fc31f15a205d4617952b1d361d5c03081c1027d0a6656881151d0a1154749845105ba1d14719417595a202640ba41c195a21f2c2208e5d063e072c617952b1d361d5c1c487ff0f36074400395cb1d1a07041ab83611b8a354c971814d021203a407f87a70682201a0e0c1cb083e57ba0bac31f02ea1e2440081c11d3105d656881cb02ea02fc03089e30146578c72e4175814205d2080c1c5063e2e3205ac31f0389015e0a485868007040432980570ed20524180800705320d1c028861d0c320254133864d0b5e0ecc19e826905f6000cbfe856713820c0a001c5790006156c28580b485f7090430e82fb1dba156cbfe8402868f187402b87690c8205241808025288e531c1208587034e52cc0f580fb21a249cc9cb86ab26f903ee1ae83eb1dba03ea14cc0570ed2052418080070532187430c8025288e531c2c381a5135e0d1c0b68a14868f45d4868863f272d0a6604a80510982052402b830105fa1874326824106660a4c1ba8299307e605c5368c9316262ecc65980992ea60f8a19ec14907410a663b482fb1dba110c250855b090e0afc3d889a711cd05b64e5833082030c0449d405782920cec18086c50ca6015c180807880af0c04362861d02da02541d082670caa090430c8271000e075414c839f00ae0b844a3843112aa143c080856713810a66c1f82fb1dba0a6209dd5f9113a0d8c09d4301803e09ac180433b8c9609ac31b42ab8dd20aaa193c6570d210af603d88fb0a3d035e0d681a301ae03841664063857a018c03380651479018e5388063162d0c466528a6d089632ba17dc36508a20d7214cc55906d1015e1028057096d0a2e0aa9677042908ae2fc831c83df020c1fa81ef2c9624b4041826d2bc657241fd41ef810627ca0e6cc61122e329a0e2c1ef05162c7c6648c6b01e6073434486e90d3e00c48348a79038a0db43a8972719a2138414c822b27360bec86c4299839a0a2c6358361193d0a2e0e68b1f19920a2c5df8299064e31f41b6868109c21a9c19d831119b2003436784d0864f0a641938c8d001a09d40e68c9f03de29e458f81c5199221b43fe886703c60db2193c28b177e07bc193429985162efc0e681ef193e0d5c6468299064f1cf4136429985162efc1b696b718fa073464f875703de29e458f81c519921a0427088730676146414c8cdf19b21d2c3308326867707340f78a79163e07146648b91062221cc074819119bd0a2e58f8cc9039a07bc64f828b191a092c0a18cd92ce209b2145c1cd163e33241458c9e85f713bc3a541cd993e2c7c664836d05f60cc435781cd1ad6334217dcb1f199209d41b684e100d6073658f81ef1992327c67382fb177e09d41b684e1039a337c3ae80ef0c5e1abc3a5832789de334217dd52b0457337c0f7845514f1089e199806a83df327c664833d03de337c1b6822b2a56339c17d822718d5) (q (ReplayFast.packedGroup 6 0x712061c87712e102be00282652fee1e54224826b0b261bbc05780c3094a081c43b85e9210e0db40ca826b000a421c0e2801f0242113cab64121800a02ec01f90b924be4aec48e856c818700143ca86ef0b32164c13297f7018502be00287950dde16642c982652fee02bc061c003048608fc00d8209120902be2cc826b015e090c0d4861e815f001413287950dde1664bfb8449047e004c01097d90cda614a054c26b076217bc0574083889a0ab2002c289010605940024055889e0712002c289000a0094090808300ba09ac5ff8055038a2c4c6498761038e0e243ff879b015231d4184866906d902a602a8005004a2ffc144826504d605446888d0f00a21f340614055800a00945ff8289015209941068055019d0836002802517fe0a241ad412185220484028828912ad04861448025041a099417482f50242001413582e685eb0ba4035800509890ba6002808302ca2ffa106c289004a08341744291800a09ac5ff844f04e908360028e110cd60a4417a820d06510bd614480051f6e5ea43f0807e852300147db82651a1e020c31c842081870014061808304d20a42174c0050186020c1348f93052304cc5ff8739288e13da144c00507490246896833d083e49e201fc03f27460cf49bb841922f101f61648288807f107c8bc403980fa00e401a826b01ee41a434f896d00d60ae401f407d90ae015c1eb8d9f007300e41358057067e099c1fa82c72ae658f4121859104fa08fa01cc26b05d22f841fa80390912010404882c905ea001c4d895eb1ad62d0c476829100fa23f4ab042f584d60fd401a89c900d61464047825f0b4500e607b803885d30ba401a84f285d31f3402b885707ae376a12fc0570d1d00d601a83a5006a592c3b480570cb20e5434783d70b06069417c826b07ea21dc6d28970806b1da402b826b10ae097c17483db09de19641ca803507ea014c6d284410a2650b2174d8370ed2531c42b825f00ae09ac1fa8d11125a0fe4bc086510a12110ca8182718bf22bca12fc76900ae528c0738583034e52ca10cc057048507aea3282e90f76163412f41e980820df20bcc2d1059e0a3207dc0571f6102563b3821880af0de43298057067a0f8202bc0950ca6000c07d805703d62ffc03540fb8caa19340018095000e18643298271086e0c040d981e905e90256329833d04d2187413581790482025407d835d1dba0c1a0bcc33d04d2187413586410006014404a89e9192632cc5368bb31b0a02640bc91790cfe45ba183c6310856309a180c3b1074209a217dc311088a1174537403380661b1217bd6570a35021e2da8086821b0084009810c85eb2ffc27b42f395f625ba152c4a3054a2822174c6f50231083e10790ac82fb34441348bfe80ab0154104817d2845026e03d95c701361a7411f42e786b6054216fc02519110b6626189d481db03b401b410180f6147c080846c855b09ac70a826b1d760c8c5d142999c96136c4bb4295892a124c018428ba272087c8d8426f902248d211dc2f308f108b62eb85db06d908861b684e92ec5073e262806a838316942c587b8837f004400982090b22164c43f823e835f010c1c64073808201ca0cac195083e10749b24195a2d2106c8b24193a51e4a8c209913482d7194cb234167833e10740ab41618d6e243c42e84410fdd055e2938d42827b01ac28f848309364d62081d85b128103163a381c4817326fc523408d811a17bc0628877018a055c081808d2a3e03940b395c909fe02e2062c0a3018a055cc3a808301ca01ac09e89c882af001c062808d01465ce4ae4826d0aa6578cc1487aa8173023407295c92a3e02e20aacc2109e104f604680a32fee4ba42f441378992138456d4103802602a4051810310460f7a086c2350cb9040e04685ee8153006c0098072811b02a42cf826b000e195c32783c9011a1ae430685e505cd02a605480e50cae193c1e4872d0d3502a60468267000e195c32783c90d7202a4a7282ef076a1a5a054c08d01ca09ac00386570c9e0f2435c86530d36552ca58829301be06bc306869312e2023407280070cae193c1e486b9076a1ba41ec941f0be2028c329864110ee2bcc3598229026e42ac204408d800e195c07280a3044217b4a9385c3020615ec08687cd05ea251405484f704fa2ffc04788bd011a28544c1410d89ae1462080d77901de03cc5ee40eb8c9e5ce2072c101014603ac2c181a701ca000ca598d830451040605180eb000e0dfc1998331058213ec0d2815681d7001c075826b010659dc19897f709f503ae051800301ca03ac16084810202179400383270476099c121966504510396062800301460ccc198869501ca35ac4e4824f08e5039606283330d2a0a4c1988b6f0dd259dc0128101000e039400182fd014619ec24f94570ece10242bd944702aa1c240d186b9078621fc2f882e9021a574420f9141060e4162086c10d283e19041338243181e04dc4b9813d080e449424191a0827b43cc10892e6826f0464206848302d504662d889da821b2d9ca7c856513f1031600380c4820717b42e097ef0aa62612080d527014604042f787692d9223c2080c2710bda164ca938007180206cc47840eb90ea211434d95c70b420c9a072c007052a03164c28bcf064e17a205fc1ad034e1d7c28e40b588fe147a051c0b50bde02d42f688450b8a028c160817a8147) (ReplayFast.packedGroup 6 0x7c016819512e2510c2ae80051f1900a6080802d04d600a2080c06901ee00b4135810108a605d2053c55d033d02265ff802d0a55012654b8986805b00b400289d3047a16440e982650f2a1044644826b0092007cb7680a712e209d421f8a970205012600289d3191201a44b683a1085d00b60248089026e21dc0028c8906da09ac0e2802d087e063c08184e109de01aa09bc26b038a1f3421f8103800a3224029408984d6003c024843f000a079a024c04900d20c6a024c005210e09ac2f7801f21560124b2f89de80930014843826b0bde05248559875181202fc04480490dea052a024c1f91756012474e4089800a421c13585ef029242ac05f814b0dea040cb0c874f30ea09946048d6b0e8a21dc3048137038e02241c48d9d13c2344a09bc26b087e2ea2044c26b09c2071c00780891b260e2414b87fa82070014843826b0bde05248559875181202fc0a586f51c0a2da42708e1e817f421c04680bf2192083c84e40bfb0ba040a05ccd4d026e02e451e40179046050c00980bf002e15742ad8577179e52c422189c70486095c11f4017817e208c00981430146552c00b81d10aee4b8c22181511ac6518a0a8c017017e15dc221882300262f3caa5819107fa1a5c0a188150866119412b8242802f208c00b954b0f3a053a05fd54b031202fc34f82932cae050c0518d1902a20554121415183261ad445293df235e2164883414facae2f3c46540bf9046005c009826104620bdcb2b8bcf130a0fec05f8d3d086e068c366414380ae588a03cc00500f103d607a90cb0832416207ac0f5067a435a09fc003048604ee129826c826b107c19e965d21ae02f409d411380ae304207ac41f20b103b6189831706d902ee02b8336813b01ec07640859ca2379c3ae80bb182a02740078b7317fe5bcc07786af02ea021428f8e3d0226361cb82945f1b6a603c7e88355110e0114995849d267102ee7288b73027e3944007809d16e65bcc05d8e530d0201ac27a8de7038e3bfc07a86a706ae0d846c38db52e0a34fa07ac00f0d022dcc1c181c71dfe1ff439388670a8a228a05dc2372a5614fa04ecde716e65bcc728809d1ca602eca958c150006093c7228143001e14c407781bd0ece03d417e97851dea221c04288031b6a044c3d487910db6361c0b982c5074250cc29b847b124902ee5b98e4b001e0bf40a78298813b2dcc17e800f013a392c26d853b12ed02766f3800f0a8a2dcc07a82fd038e1d5c1c487ff0ff61ff43e888670176074472896f30d5e04d40f18e3d1b0e36d413e8123029a25a44e188b103e2089412e809d049a33f207ac16501ea30545b9848f1bce03d460a81511a7d059607a8c151a7e2dcc0b28de702a3059c0a88e5282cf000c17e800f2a561c74291829882a3071c007868906c2579c0a88e4a82cb2dcc6f38d3f01ea30540b2835306c236d472981972bb905960e3867b001e03d460a800302a2392c26d846682a3003cae5952b1c8a394c29784d881eb34fc07a835f1bcd03d60078d3f01ea057437b40bb838e1d5c37487af070e200c3d48c150176003c099c5492e1502ee60a80bb1c8a050c125800e817702ec0e387570dd21ebc1c387fd10ce1fec3e88c15083e18ec04c9631157236d40028265191233f471482bb1f0902ee37487af1c96579c00740af80d202bc02b826c815f578c0a4805702a102a60348003210e05241208057038a09b45c982fa80d302bc03480a90006001c6868c76815301a413280a90006090c00287950175048614590668177208caa58011040a41e40df9850815b25e448840a980d202a405680052fee1e54224826b06620d340998121038a0db405d8453304502ee0018005017600fc32285d3045a435c93c907725a504ce13585e8815b000c121800504ca5fdc3ca8133018602b2099c1d304d60cc4ae4834d011502b600282df00065fdc3ca844901760cc41a69665015a04cc50a803f0fc6435c09dc585270104ce13581c50ece00b42b486a8815b09ac0e2864503bd02a603480030486001413297f7000e164405480ad03a605b404540ad84d6001c0908bf5015a0dc2090c003000a030eb44841f115502a62c880690006090c17e800504ca5fdc13585cd0b8204cc0549665011606ec0e996af04261ffc43e80c32cbe2452061c72f2d5e4ba41148d1b099e1d8421f88432f4a3992054c0052fee1644003816c80d302bc00297f70f2a09ac00380a90b2201a404685c513ba259c06182410c09030e0578069011a02a42c88007000a5fdc2e289dd12ce170409997a105920b3c12182390e06011448a4069815202bc0348243018604840028591000e5fdc4ee88771912510c4b84121800e00148438d0d02c9030e00297f704ca02a403482430b8e04cc06181211f060f82090c591040624dc13e823f0026208c16540c387422452034c0a9000a0994bfb87950892007c12081210b8e01a4134813b13d2030c0d48166818704cc002826b0176030c1ae81d3069209f4208413b803e00b2090c01f000a421c01640c391b204ec4f440a9815e0014bfb87950892001c061801f048200642f68285005a27a41ae8069015100b6002826b0059030e05780050f2a001c0619567072103f648182ce8187001413282432cca02bc00383290186048411e89d301fa25c20b2c26b17e9048613585e9000a421c3e6826b0d52)))) (q (q (ReplayFast.packedGroup 6 0x36402b803311aa404c14780cd014a0bb4a468209047a096cb3880752a0a1f1ca2b838c814b000c47287cd017a0354073873705f2047c08394eb074a05dc05240d580ae035480980030f9a23940d181a505f21cfc0838fb7051e09041a74107a10e25b40358221102d039ea23803281ab00cc001876701aa15fc4b6804a81ab000c0d282f90d5a1ac400c40bd806619b432486988163515c262807b045601aa052c31d039d024e100826c8067015c019407383aa0d0c0dc406f81ba06e2036c07b064e0aaa020c43f04c900d6af18bf4803b029428f400780ae001c00e9833072600d4003801d104100e62f288a8803b001c02b801d066235ac07294b3033a309c0d681a703661c942c1838f07e2272401c89130aa900e60c381c301610076003801d306e015c3188039139217847c983ab10ee0f44613838f07e2141c5114039800e0074c1b806f00d50076003801d2966309c0d382470b063e4c01ac06f0a590076318801d000e00e4613808d0cae00d419f804100da3e4c1c187d480db2724254827100d500e64258214800f015c003808f01cd001e02b863130661a3c4dd8041007252cc613806d0366001c123805700de01cc1998da1066101ce02b81948073015cc19868f0c6226ec03688b3184e009401c89fb00fd01be30384550699010603987690e6e015c318801d0082024c05e806f00da0c5cbda8045116502f602080730eca1da42ae826100ae0eac4e480b19b1e4692049c3a7008301040588f210126037a020c0730ed2015c318801d06fa0dcc06a8041008a02f403788b2817b18c400e837d00e61da41d580bc81ab18c400e837d00e61da439b89751f02035425f806d017b2724113407380ae099c31886590bca01cca598c270302037c058860d020d01ce02b86310cb201bc00e8073008a0f7a047c0a30bca01bc0478333017a13cc25882cd30260c441e140bd8666023c051806f09de188a048c92d065601fa047c33301460f54048806f0c9e10f41c7808f0aa20b3419882e502621332047c64f011d02463b49884811f0cc40378657087a0e3c05182cd07aa137c14983b10f86614417281310c2a24ac0478981082e101496b408fb02a08440f9407796ee32cc030823e80df510403f81e9125a099c037833304860afc607406f9a22085404783ba80130cf4b2a800900de552c19e96551a32002403b88230022507c00b86e9024e191404880f520ba413c8288847056a055c45581192cee17d42f9905520be094c607409191f2024405e88ab024204ec12141218eca18cc30540bda26219140b040918c8a1ba410f902d2b3e070203bc8f9283e44e4892918d2362419c8bd8121056a222c7b040099046004c00b86e91a320cf4aa5841f00ee002407a9083213605a42d58287066a101c121861121e618341fd400980ee107c093833d2a9602f4048821f026a16aca4285850012218c90a4077883e346409380172caa0cf4aa5803f221648d495393e1017a05a414d82b5009a06ecbcf841d080e1a541219689282a4fd403b950681230e8419e80bd1046004c13c801707aa0cf4aa580910a2a0a6c121841d02c64a8c2a6870f02ce3694229817285370b5400b427992e6107c20291328237028c08d4213b01609e20d0c1a1087e084a04ec6fb0139053e228844f03bd0016002829a800f001c0a7413f800a04fa09dc0050275030600280c08067001401940c5800a03121cac0050de10e460028ac4813f001404f42bd800a0af20a3c005028d0e3e00386b8871b00143704387800a185a1c2c0050e410e0e00383fe81bf001406f4279800e09e20c2c00503090e06002839a80c7001403142d3800a0b4a005c00500150df600389b086070014181437b800e11f20c0c00703010de600285de86eb001c6a041d9800a07621b9c005119d0dc6002892e85bb001416e4369800a2b821b3c0070f4d0d9600283d286bf001433741c9800a07221adc00707990d66003852086ab001c2b54353800a24e21a8c0052a1d02e600280b8869b00142894349800a117a1a3c0050f550d060028a84867f00145f04337800a275a194c00713110c9e00288fa863300145cb4019800e006218bc0070cbd0c5600384ea8623001c314430f800a1cc2184c0052e490c1e00297748603001c20542fb800e0fba136c00504d9075600281d485ef001451e42f5800a2912174c005150d0b9e0028a9285bf001454042cb800a2a0a15dc00515110ab60028a30853300145394297800a292a148c00514d50a2e0028a9a851300145344285800a28d2135c005159109a60028a3a84cb0014550425d800a2922126c00515c9092e0028a9e847f001455e4237800a29b2112c0051471084e0028ab0841f001456d420d800a295a103c00514e108160028ad28407001456641f9800a2a8a0f3c0051595078e0028aaa83bf001454741d3800a28ba0dfc005157506ee0028a4c835300145214197800a28fa0c9c005148d06460028a7c831f00145764189800a29420b9c00514bd05b60028a2c82cf001452e4165800a2ba20a8c00515d5052e0028a36826f00145524103800a2ab2080c005155d02260028a8a810700145204069954e00160028069066500b6322824880530e744e3401fa4da087c9b54005805a00141d8844f09c6020c29f40058112001400f8242800b01a44b680290112) (q (ReplayFast.packedGroup 6 0x1440738181079e00741d88295005e01ac02883b101ce0f3c12486bb0c8a04149ee402f80d601440c083b101ce0f3c14a802f080a0202017c06b03021afc1d8805101ce0f3c14a86bd27c6007401d808704e6085c09681ed018e032c06487b5280a00bc3e08677035e4bd40bc81fa842f01ac0c086bd00a20ec407383cf052a06bc10b429584e60a5435e86bf054a56f49ea4295852a1aec20b93ca852b09cc1528bd0830301ac13980c1859e1e62040c6bd0d7e359c14a93f7048e505a035c18101820144073806b0e160bd40c0406b85f201740408181076201ac5e4880f0f7e030428f8663073210b401f808d05710be60358645001d0606895805d0102014407384ec818301740c080c085eb0ec4035805d2b7a0202060c0c1076201ac02e808100a2039c9358bc9101e1efc9b6933730fa45a20c0c417010101ae02e808100a201ac0c0849709220bd40f4936685eb017402880c10301007628f8031003a1af491540b5a9e6121410e80b480a3009402883d7000a34420e7c1cf0882070216fc1ef07b900ae090802b02010546143843f02a10b76003892c849b117422c824c844308b40e24175844205d2003c1690e26090ca2180070c2105a6389822e800f001c0b44027800e009a062c0070189053e003814e8127001c0494095800e025201ac007006904fe003813e8277001c09d4085800e0212002c0070009003e003800e83df001c0f74175800e05d20e2c0070389051e003814685a7001c36f42bd800e0dda158c00712950aae00383868543001c361429b800e1daa14cc007070906160038184836f001c0db428f800e0b4a03ac00700e90a360038378850f001c1c54283800e0dc213cc00705b909d6003836884e3001c1b2426d800e0d7a133c0070e5d072600381c880ab001c02a4265800e1402130c0070691097e00383468497001c1a0423f800e0dfa115c0072b91089e00383088443001c1824219800e547a10ac0070bd1082600385ee83ff001c17a41f3800e2f7a0f1c0071a4d077e0038dd6839f001c6fa41c3800e2e9a0e0c00703c506fe00381de8377001c60241b3800e2cea0d6c0071ab906ae0038e1a82cb001c0b24151800e05420d0c0071ae106760038eac8337001c75c4199800e3aea0bfc00716c905f60038e0a82c7001c6264123800e2ea2090c0071c39047e0038ebe8233001c6b240e1800e09b205dc6f5007d02b6003830e81430f04ade408f8602183c5da408b800e03845b44059800e09d202bc29d005d00e601c9688809309cc15892aa80731bd4014cc29095a05fa003c007004a00a4260803900920f942624049800e0cc42f080298052015c496802900ae08a400380390052015c0128119184e01243b48121023e18b419983310486023c0e89691183a022c02c81230342014e029836d08820a640e982910d5e081a047c00700ae00e4024876904860cc4199811f0242002405d8029184e046412f8127004a023c0d08d59001a0c0cbcb819b09de004c00d855b0c4a0dd2047c00700ae02b43054049807200240148c27000e00941a981a12a96244201cc0a102c6001c0248583034600a42f2808f306e193c32b83311ad610041ac819901ca00e42ad416382c605f20cdc0570b1d05f6050808f07aa00a402b8d8882c7001c050808f02530f546b5833081430e84047c0290b3d012602b808e800f0284003802900ae25c41a68441009102860148057014224b40b18970814300a402b892d005202841cf807900ae0e8c0948970814301e40504163824e2ffa014c19b000e01e401480a102c606740cd41638336001c1d080290336001c02b817c80530ccc02b82430e0200a40b141a180ae030a0cdd4430431065615080f48253015c1a6812908822a5c58a41878c0215720c0c711010105de172834482e703d410f803e82d359c4136408182ce05a403c80811afe4d1a0b4d65d02cf059c85d833d0335059e20c9056814f09840534161843e4b7a0afc4570d0e06fa013c14f089e1144343816480031d4435281ab0002009cbeb882f0c861b0209ac1351a6a115c16f413585be04d42288d2c826b0b7c00384411a5d031603280c48087010c0af413186460a0a059c0b303fd048602b8d62823f015c32c404b8006012a066c0570199046602b96b281bb069406e41178e0e2742085c0331229041e19185fc81f70efc2b740018ea20002073c63d006503863098b6481ab052405840cf80ae09b41208b92816303ec05880cf00ae035419e800300f204aa06ac6ff08ba0c1a067c057022d02c602b836500065c5c0678bff01621c7c72a40cf80ae021405ec457049502c602b80032d1a0722052c057029201d204acb8708ba0c9a03ac39100e901f618382bc80eb068404240198066006402b863d0bdd00660a48079029201d419e800300320904a13807d0782042c3ef8c610096108a03ac69f0c9200ca00cc07502920064001811d014901d600c8075051a5eb433a8b2d00ae000c04a9012814b2cb427b4075806603840108019291e015c03a8475061a591a03ac01502921f7403c859b0006052400c80150fba0bfc0674019829200cc03a81d1014a0064120800307422d3405840198cda1a640f08591003101d6aec8075000601e4472805712da0ae41ca8d21218901d601980a505da015c46a80cd202601d411e832080eb) (ReplayFast.packedGroup 6 0x22e28c8059813a0612020c4570081002eae58013000e0524005402d8112070402c817f024205f403083c4801700bc0448b67001614642ec80950c26503c11f86970126504c0ac86811b4607e44d58bfd16be025c6fd4013805e022400395cb09de002c2ec814901c2004c0168a0f002e506caf182790d0200aa005c00b001e01640bf81bb024225ec0be402d811208fc11583d50146024449695e307f60e9c00e800f03f20a6467f8dfa8027038427795cb000e05240db802d047e08ac1ea80a3002624b4af183a707f500b6044802f000e022c19281b701c2572c00584ef014a578c016802b050607043a88681136502960708051000e0524b38885b05b222ac13284b4813b1384060409596d2040467f8e0e8127005418d83330d061a649b64089838a115c14840838006272440c807d90b6038203ac2c9284e0052036c24d0332116c0b24037855e00da02fc00709f1013e18c81c480930ae416780148037006c12e800700d9006e00d816d03fe184c2a5801b0016052c0e9816d03fe064c1a685d90e52234a00dc1ff00be001c12e819305ee07fc0a58049050a1d540d4844f003608943a28184803707fc309819700920a14368801b03fe1d4c0c986810dfa223c43e834d009d012600d81ff009201d4af1826680eb1ba4025801501aa184c344869f274d012600d81ff00da184c2a28075010610fc0248269089e118c1128745032d01d60a695670a9e230476e406d83fe017e22981a88037006c133804dabc6038200dc14b06ae0a141b0801503fe074400d92e3021203fc1b3843f04d1006e1ab828503fe0534ab38361002a1ba4ae5843f04d2013400d83fd086501360e892e311620df4be2891f04722f143a294eb048603340b5820b0151012e0e8814d0fd61cf411987410b7e22c413196b9019a090a024c1ff0ea606340a54015826a0054026804b009209b400381a103e60d8c02f88030f520264099800e80bf09b400381a1009607cc1b187572e560122027c6a5098e5cb2025c04b009b00540d9404b84da012c1258cf9009e001c15e87990e8a10a40ae83b10092072c15083890ffe21f40268d4f2e26138436383ae809b072c1c487ff10fa20cc3cd84d5022a55bcbd2883d0262585c0a2804d00be173c1d6850528b5013e136804b04961e643a28007167e35843578d56809700540a78084809300540df403180a201e2013c16700d601e200ac79908ae005415d826d000e0b9c06a8613004e0ba4b8984c72ebd009e00382e70c26130417482ad0a8a5c4c02480010aee0224aa8806c802b09b422b814f04961d14165401381220072008c5dd0441001e00887672a56004c00a9829288e01ec0d280272b8e1b2c003869b03160d6c3368229017200c422b82b080635a0c37c4027802a00c40138767288e069c0d280112a5601ecc14865100261584be7804f0976012a027c00f3026091c14f87c7087e3512025c00f08ae01d2018c0132f9e00540138767288e069c008952b00f660a432880313026091c3e3829f049500c600880152a5601ec0189457165a0cb409e4031802a0044a95807b05e600c42ca8673016d00c600a80110ece511c0d3952b00f623ac21b824a804f54ac0088013002a01f403d8027063a0ccc68840278b520b5c1a584970936107c88c4015802a004c008952b009e009c02580092caa093c049808509de00c2049c07b283e10fc22b802d064e420c90a923504de03ea018d52b00f61e4404982b1006202543cc81ad03c607cc08c81b302821b4c231854701550256343819d0336077c0e18163037a0342049c07b08ae00b419390832396485413780872c89012e01380112a5601ec027801300fa060c02585a909de02140af827080fb004c16e807c8103115c0e2407d802601fa013c04f002a0044a95807b004e049c04a811b006101d61748205041a07e417b825103cd013e00784c100260044a95824f08ae0ba41018205041a14d43ac82f703ea07e2025c07f125a15e400e809107da166441f401d82e2106420f804e802b597403c805130520044a95807b002600940f782dd0039004e0a48011014a1d9c00180130b02069c0d281a32a560904a7080150c36033c0f0893700fa027422e8174802b03c421b401392da012a008c0110292004c0258059089e2ffa009c01102921d9c03a8003019e11a426582cf05921c6404980d92a7900460638011002624b4121952b0f221d9c38b86d70daa0204a1c80fd0662038411a802502765f3c3e3856101660054022815b01ba06c408b92e9019502ce1bd980f068609fc03789750af202cc065c2ab0451004e040822e8023031c0408169125a031c384808102d21d9ca9583a11046552c1218011002a004c0d2944703ca049406582f105d60b1a009c6950102031c41180152a5602340098243074205a4082815b0d0a045e2bc81b906aa0e02082c24304660382065c3b304ae0382063c767305216040d395a90e3a1c6c34a80a3018e01441f088230026090c1098253022d031e38d83011ef201d2040c24f0ece15342c081a703460ea40a4808107e601d2060c00f1bda112c0fc40818db21c6438d8695062a3de42dc40498d3e5c4ca0c402f8356115c081401d80a2007403580e7005e0a4c0ee8049023a0204322800f08ee0bca040d1c905664aa2017c051003a06d4060401d80d6))) (q (ReplayFast.packedGroup 6 0xa04171806f00e600b42868276803f0384000800d0026006c843833d10b5003e015800c80030004007801b07be0822007c00104120384af1800f04bd006600d8172802f006c010400180020034198801b0002000c1709689082e00fa000c0e1006200bc00b801900023f44119824280030054000801b01da059c00689e9056e007a018c01b052600c41618035001a002c050801b12861c4424c821d0436420201ac03105860a4c070801b006a0034015800b1f92236c00595bd016a044c121403581c2006c0068031001600ac1618293008600d401e8143048500d600d80e10056075c4f4801105de080412d825904fa19b41618047029200d40ea80a7030e043c04780e30169011e02f835c80870044ade40318526010c00880310036003428c88770016059cade8497003d00c60218011059e09f401880e100360034015800b03ae27a44a1825905da1244121819f0066001c21a816e80630a4cade803080870b3c01d800d0036002c20a819e807f00fc1088160807f006c02340218042087c13d403780361e8a017c01b002a00bc0b3851f056a4cac01f83cb13d20dac0798679265900c6006800b8036002a017c2a9006d006e006805d00f200c4073801b002606bc012802708de0874124401b80f200c416f400d81c202040178191003600041b68323015a071c0e2975b0ffa219c021828d001a0ce4a43828900960052021c00103220a5cbb38206805f001c056401b8102006a010d1c923b208448404013aa9602340248333005e0e841ea80e12bc60004aa580e505fa039cb2585cd009e08640758215047e0cc40868013059a037413f859700a653c412f82ab030a010c0039843253a071c030802106ae1bd4a8e828a809f04a41d0402f87420f5407080e7005d008614380208077013c05680350075013e01d8149004607a40278051827e030a027c03b0292008c0f4804d80fa421a011c03b029251040118035048618440854023809a008c00b82bf00760524a2088dd03b6270a026c03b006a008c00b82bf09e622ec4bc809f047e511409785c5097e08f406d823a804700ec01a802301c2052442d4023809a023403a823f1316008a026c03b0292041201dc4f90022001c0428153039207a400b84c101d213d402780e117fe578c0b3822700761a0402682c3130a517c02880bf04160964b5c84b880a3329c1b68237162631d4340889e807300e4c1f404f802e0afc001807d02f501360f4801700222ffc0b3808504124dac322936d015e01062ec8350805f09541214017866600bc00b8035803a038200bc0e1005e014402080170002005401a83e12bc60c4c0468261284e0d845d6848b03b1005e017814900a20f5416d824300ea026c00b802b0069010619980f700f500be017807a80770d441b6402f87460054017848f0076000c38e804116b100ee104807901ee02c4247802f002a0edc3ef803a805f0044104848f00f2013407b80b104861f7c070802f00560732026c04d091a013c21a825501c1013e171832e809b005403a8003061501060e48361000100ee38e816700e204ac03b402fa2d64db42129348805b14441a1402b84a6421a008c02b000e0ec4008802d005e08b41b680010076006c1a6819109d2071ca8e868100c500ee008845d00590046008836d00820ec403c802b000e0384000803b063e059c198804d045a072407a836306ae058c39e81de809b0ec403c801106da0004015803b063e059c1988041038e001c15e8209044607c4027804d00a9013e18f81c707121ffc3cd84d3041e11740ce404d8006442c40c82c101ea1bd4886403b803611740e14011876201e40158209002200ec886800502ce000c885909901c200041988245009e02ec00d80070099013e168875d02ce13a408381c71f4e3bd43da87ff0f821f6c3cd887d054e04e436490b502221a8c17081fd2151013622e81228077001433d801100820a4c1d880790412059c00182c50582442c84c9081216a16c401d80c928ba1ef43c9804f009a43fa027c4dd09d203e2026c4c1009a114400d404d802226a40004041876201e4015800704120054020804f0022013407a82b72131013e020802b000e013c02ac11f08ba063a027c3b100f203d4027822d08a20592027c3b1000e02c403c820922161bd4026c69f2219010602a802f80ca019c00d402d818a0712015c06d028e0ec4104801100f200ac27489268057051c033833a80430544135401d80a2003c1f081490486005e007825504a6005c00e8045009212cc1998331050207da00ed5e304a6005c12a8235001e0144010833306620ca402d897501ae09fc0dc82cd06f615e46b9801c8043421c027401d800e0ccc198832900b625d413f8b3d0ab608c45a9804e802f001c00b400fabc609e4af1822b047e0f54051814909de24b41fb83fb004253c403f854f074e0072005c82913450006000804d066d0006000800f0015004e40e80e0801f113c05e400b8002021422881c08003001c044800b00261d140078001012a387a000cb6708ae040c034801b026e07e43408000801f070409081ab05a6003c340802c802701040e7400b800e572c009800b0e8a0224017808b28ae118402c8185064a024c01580c101de0242049c1890376112c5fd40918a8a1a0433284a70bb220b40e081bb0f1a1e7c03080990dd5) (q (ReplayFast.packedGroup 4 0x24001833d003602bc005841902ad002600b8009000200660468074802f0034004801b0099002600e8017001a01f400a80010012004c07282cd004601fa004c243002a000400d96891156007caa687bb10e200241668039003200ec02282d50ce2074413a401980365a2400c801500020b34014803b008a5ed45a98155081e3ca413b401d803a005c0068015048604ec000801f01ca0b34010801b01fe04ec0708331046a0bec1be80d31229008600a82430276004400f823f01ca006c39984df28ba1ef4406802100020b34070833104662064147800729ee020c6bd929d2b7a10941b74021803603d401b984322061c1200ec00d048604ec00d80130185005e0068001003600740728017032a084403e8906803b0074aa580e110b6007e01f801b2d121094455401d80021ecc00e80e5043e0a8a00ec001003603d415a829d20dd005e00082b700ad0006000866d002e1a6a000c01700020b6c0008013002e005433980190019005e00d801f057e507c14982c10002004c001808728ba1eec43880e1048601f400680190052005cb448039115616b4213841316a6008400381c9003a26bc24d858903d61764124402181c2095c119800d0036000419882e500420b5414d81770766142c287827680430b0400d800d01c2095415f81d50662) (ReplayFast.packedGroup 2 0x68005000600444bf80850412003401380410001000e00280030412001a002c00500260524004400582920012000c00124d10016003800b000a01aa005c00701c2003c06f4009800259fa003c00d004a0142000c0090006000400380190015001e0048033000e0a4c06a400b802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36205 : (runProg 6 (evenMask 217) (s36205,get4 s36205 0) p36205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h82 h84 h86 h88 h94 h96 h99 h104 h106 h114 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z6578 u99 99),(R u1 Z3 1)⟩,⟨Z961,Z4680,(R Z7125 u94 94),Z961⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5143 u96 96),Z7837,(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2732 113),(R (R Z5735 u96 96) u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,Z6745,(R u1 Z200 1)⟩,⟨Z1265,(R Z4815 u96 96),(R Z7251 u82 82),Z1265⟩,⟨Z2139,(R (R Z5247 u84 84) u96 96),Z2139,Z2139⟩,⟨Z2977,(R Z5838 u106 106),Z2977,Z2977⟩⟩,⟨⟨(R Z506 u76 76),Z4150,Z6876,(R Z506 u76 76)⟩,⟨Z1396,(R Z4917 u76 76),Z7450,Z1396⟩,⟨Z2317,(R Z5481 u106 106),Z2317,Z2317⟩,⟨Z3201,Z6023,Z3201,Z3201⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4458,(R Z6996 u70 70),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1627 u24 24),(R Z5033 u76 76),(R (R Z7703 u94 94) u99 99),(R Z1627 u24 24)⟩,⟨(R Z2504 u104 104),(R (R Z5606 u96 96) u124 124),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3359,Z6234,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,Z6619,(R u65 Z28 65)⟩,⟨Z990,Z4718,Z7159,Z990⟩,⟨(R u38 Z1941 38),Z5168,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2806,(R Z5761 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3959,(R Z6768 u94 94),(R u15 Z308 15)⟩,⟨Z1295,(R Z4851 u96 96),(R Z7287 u82 82),Z1295⟩,⟨Z2155,(R (R (R Z5266 u84 84) u96 96) u124 124),Z2155,Z2155⟩,⟨Z3018,Z5854,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R Z6897 u70 70),(R u79 Z556 79)⟩,⟨Z1412,(R (R (R Z4935 u76 76) u84 84) u124 124),Z7623,Z1412⟩,⟨Z2347,(R Z5521 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R (R Z6067 u70 70) u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4510,(R Z7025 u70 70),(R u15 Z741 15)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R Z5049 u76 76) u124 124),(R Z7729 u94 94),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2538 113),(R Z5655 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3446,(R Z6314 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z6691,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4746 u76 76),(R Z7178 u82 82),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5184,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2859,Z5778,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),Z4034,Z6824,(R u88 Z385 88)⟩,⟨Z1318,Z4877,Z7338,Z1318⟩,⟨Z2242,(R Z5291 u84 84),Z2242,Z2242⟩,⟨Z3092,Z5875,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),Z4314,(R (R Z6921 u70 70) u94 94),(R u15 Z621 15)⟩,⟨Z1471,(R Z4979 u76 76),Z7647,Z1471⟩,⟨(R u38 Z2363 38),(R Z5549 u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),(R Z6103 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4550 u96 96),(R Z7045 u82 82),(R u15 Z761 15)⟩,⟨(R u40 Z1829 40),(R (R Z5071 u84 84) u124 124),Z7757,(R u40 Z1829 40)⟩,⟨(R u113 Z2621 113),Z5686,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z6454,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3799,(R Z6726 u70 70),Z158⟩,⟨Z1174,(R Z4766 u124 124),(R Z7228 u82 82),Z1174⟩,⟨Z2083,(R Z5225 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z5822 u106 106),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4106 u76 76),Z6843,(R u65 Z449 65)⟩,⟨Z1369,(R Z4896 u124 124),Z7360,Z1369⟩,⟨Z2258,(R (R Z5308 u84 84) u124 124),Z2258,Z2258⟩,⟨(R u127 Z3164 127),Z5960,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,Z4368,(R Z6976 u70 70),Z679⟩,⟨Z1513,(R (R Z5006 u76 76) u96 96),Z7681,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5576,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6170 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4646,Z7104,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5113 u124 124),(R Z7794 u99 99),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2670,(R Z5711 u96 96),Z2670,Z2670⟩,⟨Z3561,Z6538,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z6587 u99 99),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z4694,Z7131,(R Z966 u84 84)⟩,⟨(R u38 Z1929 38),(R Z5147 u96 96),Z7843,(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),(R Z5739 u96 96),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R Z6751 u82 82),(R u1 Z213 1)⟩,⟨Z1282,Z4820,(R Z7255 u82 82),Z1282⟩,⟨Z2143,(R Z5253 u84 84),Z2143,Z2143⟩,⟨Z2984,(R Z5842 u106 106),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u106 106),(R Z4164 u106 106),Z6880,(R Z510 u106 106)⟩,⟨Z1400,(R (R Z4922 u76 76) u84 84),Z7577,Z1400⟩,⟨Z2326,(R Z5491 u106 106),Z2326,Z2326⟩,⟨Z3209,(R Z6030 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4468,(R Z7000 u70 70),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),(R (R Z5037 u76 76) u106 106),(R Z7710 u94 94),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),Z5628,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z6252 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z6663,(R u65 Z34 65)⟩,⟨Z1038,Z4728,Z7163,Z1038⟩,⟨Z1977,(R Z5172 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2821 63),Z5765,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u84 84),Z6776,(R u79 Z331 79)⟩,⟨Z1299,(R Z4855 u96 96),(R Z7291 u82 82),Z1299⟩,⟨Z2189,(R Z5271 u84 84),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z5858 u124 124),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,(R (R Z4210 u84 84) u96 96),(R (R Z6901 u70 70) u82 82),Z579⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z4959 u76 76) u106 106),Z7632,(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2351,(R Z5530 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6079 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4524 u96 96),(R Z7029 u70 70),(R u79 Z745 79)⟩,⟨Z1786,(R Z5055 u76 76),(R Z7736 u99 99),Z1786⟩,⟨(R u49 Z2544 49),(R Z5660 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z6402,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z6703,Z88⟩,⟨Z1142,(R Z4750 u76 76),(R Z7184 u82 82),Z1142⟩,⟨(R u40 Z2039 40),(R Z5188 u124 124),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2881 u24 24),Z5782,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4044 u124 124),Z6828,(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4882,(R Z7343 u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2246,(R (R Z5295 u84 84) u106 106),Z2246,Z2246⟩,⟨Z3096,Z5903,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),Z4340,(R Z6929 u70 70),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),(R Z4986 u76 76),Z7651,(R Z1494 u94 94)⟩,⟨Z2367,Z5563,Z2367,Z2367⟩,⟨(R u127 Z3260 127),Z6131,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4578,(R Z7050 u82 82),(R u15 Z765 15)⟩,⟨Z1833,(R Z5091 u96 96),Z7761,Z1833⟩,⟨(R u113 Z2635 113),(R Z5692 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,Z6482,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z162,Z3826,(R Z6731 u82 82),Z162⟩,⟨(R u88 Z1218 88),(R Z4772 u84 84),(R Z7235 u82 82),(R u88 Z1218 88)⟩,⟨Z2107,(R Z5231 u84 84),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R Z5826 u124 124),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R (R Z4116 u76 76) u124 124),(R Z6851 u99 99),Z459⟩,⟨Z1376,(R Z4901 u124 124),Z7387,Z1376⟩,⟨Z2262,(R (R Z5312 u84 84) u124 124),Z2262,Z2262⟩,⟨Z3177,Z5982,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4410,(R Z6980 u70 70),Z688⟩,⟨(R Z1522 u22 22),(R (R Z5011 u76 76) u96 96),Z7685,(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5581,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6194 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4654 u106 106),(R Z7109 u99 99),(R Z886 u22 22)⟩,⟨Z1871,(R Z5127 u96 96),Z7807,Z1871⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R Z5715 u96 96) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,⟨Z3577,Z6550,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z6595 u99 99),(R u65 Z19 65)⟩,⟨Z973,(R Z4703 u124 124),Z7135,Z973⟩,⟨(R u38 Z1933 38),Z5152,Z7847,(R u38 Z1933 38)⟩,⟨Z2753,(R Z5744 u96 96),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R (R Z6755 u82 82) u99 99),(R u65 Z238 65)⟩,⟨Z1287,(R Z4824 u124 124),(R Z7270 u82 82),Z1287⟩,⟨Z2147,(R Z5257 u84 84),Z2147,Z2147⟩,⟨Z2990,(R Z5846 u106 106),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z517 15),Z4172,(R (R Z6884 u70 70) u82 82),(R u15 Z517 15)⟩,⟨Z1404,(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7587 u94 94),Z1404⟩,⟨Z2330,Z5503,Z2330,Z2330⟩,⟨Z3217,(R Z6038 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z730 15),Z4484,(R Z7011 u70 70),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5041 u76 76) u106 106),(R Z7720 u94 94),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),(R Z5635 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z6274,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z6674,(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R Z4737 u76 76),Z7167,(R Z1048 u22 22)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5176 u106 106) u124 124),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z2840 127),(R Z5770 u106 106),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4006 u96 96),Z6790,(R u79 Z341 79)⟩,⟨Z1303,Z4860,Z7297,Z1303⟩,⟨Z2218,(R (R Z5275 u84 84) u124 124),Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R Z5862 u124 124),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R (R Z4226 u84 84) u106 106),(R (R (R Z6908 u70 70) u82 82) u99 99),Z586⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z4968 u76 76) u96 96),(R Z7638 u94 94),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2355,(R (R Z5535 u96 96) u106 106),Z2355,Z2355⟩,⟨(R u63 Z3244 63),(R Z6086 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4532 u96 96),(R Z7034 u70 70),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5062 u84 84) u96 96),Z7743,Z1818⟩,⟨(R u49 Z2548 49),(R Z5665 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,Z6426,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R (R Z6714 u70 70) u82 82),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z4757 u96 96),(R Z7190 u82 82),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5192 u124 124),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2896,(R Z5786 u124 124),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4054 u76 76) u84 84),(R Z6834 u94 94),(R u1 Z424 1)⟩,⟨Z1341,(R Z4886 u106 106),(R Z7350 u94 94),Z1341⟩,⟨Z2250,(R Z5300 u84 84),Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R Z5919 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4350,(R Z6943 u70 70),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z4995 u76 76) u106 106),Z7665,Z1499⟩,⟨Z2384,(R Z5568 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3265 63),Z6147,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4624 u106 106),(R Z7057 u94 94),(R u79 Z788 79)⟩,⟨(R u40 Z1837 40),Z5103,Z7765,(R u40 Z1837 40)⟩,⟨Z2656,(R Z5700 u124 124),Z2656,Z2656⟩,⟨Z3536,(R (R Z6498 u94 94) u99 99),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z180,Z3847,Z6736,Z180⟩,⟨Z1236,(R (R Z4777 u84 84) u106 106),(R (R Z7240 u82 82) u94 94),Z1236⟩,⟨Z2122,(R Z5235 u84 84),Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R Z5830 u124 124),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z474,Z4130,Z6857,Z474⟩,⟨Z1383,(R Z4907 u76 76),Z7392,Z1383⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5447 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3192,(R Z5995 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z692,(R Z4428 u96 96),(R (R Z6984 u70 70) u94 94),Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5017 u76 76),(R Z7689 u94 94),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z5585,Z2454,Z2454⟩,⟨Z3320,(R Z6211 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z917,(R Z4663 u106 106),Z7114,Z917⟩,⟨Z1911,Z5134,Z7813,Z1911⟩,⟨Z2700,(R Z5727 u96 96),Z2700,Z2700⟩,⟨Z3589,Z6558,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z6611,(R u65 Z23 65)⟩,⟨Z980,Z4710,Z7146,Z980⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5156,Z7851,(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u86 Z2783 86),(R Z5749 u96 96),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u38 Z262 38),Z3882,(R Z6761 u82 82),(R u38 Z262 38)⟩,⟨Z1291,(R Z4838 u96 96),(R Z7283 u82 82),Z1291⟩,⟨Z2151,(R (R Z5262 u84 84) u96 96),Z2151,Z2151⟩,⟨(R (R Z3013 u114 114) u124 124),(R (R Z5850 u106 106) u124 124),(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4180,(R Z6891 u70 70),(R u15 Z531 15)⟩,⟨Z1408,(R (R Z4931 u76 76) u84 84),Z7608,Z1408⟩,⟨Z2342,Z5511,Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R (R Z6058 u70 70) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),Z4498,(R Z7015 u70 70),(R u15 Z734 15)⟩,⟨Z1712,(R (R Z5045 u76 76) u124 124),(R Z7725 u94 94),Z1712⟩,⟨(R u113 Z2534 113),Z5647,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,Z6290,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,Z6683,(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R Z4741 u76 76),Z7172,(R u86 Z1057 86)⟩,⟨(R Z2029 u99 99),Z5180,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z2849 127),Z5774,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,(R Z4022 u106 106),(R Z6818 u94 94),Z349⟩,⟨Z1307,Z4865,Z7331,Z1307⟩,⟨(R Z2237 u99 99),(R Z5287 u84 84),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3085,(R Z5866 u124 124),Z3085,Z3085⟩⟩,⟨⟨Z590,(R Z4240 u84 84),(R (R Z6915 u70 70) u82 82),Z590⟩,⟨Z1464,(R Z4975 u76 76),(R Z7642 u94 94),Z1464⟩,⟨(R u38 Z2359 38),(R Z5541 u96 96),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R Z6094 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4540 u96 96),(R Z7040 u82 82),(R u79 Z757 79)⟩,⟨(R u40 Z1823 40),(R Z5067 u84 84),Z7747,(R u40 Z1823 40)⟩,⟨Z2594,Z5671,Z2594,Z2594⟩,⟨Z3491,Z6442,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R (R Z6720 u70 70) u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),Z4762,(R Z7222 u82 82),(R u88 Z1161 88)⟩,⟨(R u40 Z2047 40),(R (R Z5220 u84 84) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2906 u104 104),(R Z5818 u106 106),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),(R Z6838 u94 94),(R u65 Z440 65)⟩,⟨Z1355,Z4891,Z7356,Z1355⟩,⟨Z2254,(R Z5304 u84 84),Z2254,Z2254⟩,⟨(R u127 Z3153 127),(R Z5954 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R (R Z6971 u70 70) u94 94),(R u79 Z660 79)⟩,⟨Z1506,(R Z5001 u76 76),Z7677,Z1506⟩,⟨(R Z2398 u102 102),Z5572,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z6159,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4636,Z7065,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1860,(R Z5108 u106 106),(R Z7770 u99 99),Z1860⟩,⟨Z2665,Z5706,Z2665,Z2665⟩,⟨Z3543,(R Z6523 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3858,Z6740,(R (R Z192 u76 76) u84 84)⟩,⟨Z1259,(R Z4781 u84 84),(R (R Z7246 u82 82) u94 94),Z1259⟩,⟨(R Z2134 u106 106),(R Z5242 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z5834,Z2961,Z2961⟩⟩,⟨⟨Z483,Z4140,Z6870,Z483⟩,⟨Z1392,(R Z4913 u76 76),Z7429,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5463 u96 96),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3197,Z6014,Z3197,Z3197⟩⟩,⟨⟨Z696,Z4450,(R (R Z6989 u70 70) u94 94),Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5029 u76 76) u106 106),(R Z7695 u94 94),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2493,(R Z5596 u124 124),Z2493,Z2493⟩,⟨Z3328,(R Z6223 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z935,(R Z4672 u106 106),(R Z7118 u94 94),Z935⟩,⟨(R Z1919 u102 102),(R Z5138 u96 96),Z7817,(R Z1919 u102 102)⟩,⟨(R u49 Z2718 49),(R Z5731 u96 96),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3613,Z6566,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z6579 u99 99),(R u1 Z4 1)⟩,⟨Z963,Z4684,(R Z7126 u94 94),Z963⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5144 u96 96),Z7839,(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2733 113),(R (R (R Z5736 u96 96) u106 106) u124 124),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3864,Z6746,(R u1 Z201 1)⟩,⟨Z1268,Z4816,(R Z7252 u82 82),Z1268⟩,⟨Z2140,(R Z5248 u84 84),Z2140,Z2140⟩,⟨Z2978,(R Z5839 u106 106),Z2978,Z2978⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4158,Z6877,(R (R Z507 u76 76) u106 106)⟩,⟨Z1397,(R Z4918 u76 76),Z7479,Z1397⟩,⟨Z2318,Z5487,Z2318,Z2318⟩,⟨Z3202,Z6026,Z3202,Z3202⟩⟩,⟨⟨(R Z719 u70 70),Z4460,(R Z6997 u70 70),(R Z719 u70 70)⟩,⟨(R Z1628 u24 24),(R (R Z5034 u76 76) u124 124),(R Z7707 u94 94),(R Z1628 u24 24)⟩,⟨(R Z2505 u104 104),(R Z5607 u96 96),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3372,Z6242,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,Z6627,(R u65 Z29 65)⟩,⟨(R Z995 u24 24),Z4720,Z7160,(R Z995 u24 24)⟩,⟨(R u38 Z1942 38),Z5169,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2808 63),Z5762,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3978,Z6769,(R u15 Z309 15)⟩,⟨Z1296,(R (R Z4852 u96 96) u106 106),(R Z7288 u82 82),Z1296⟩,⟨Z2156,(R (R Z5267 u84 84) u96 96),Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R Z5855 u124 124),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4194 u84 84),(R Z6898 u70 70),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z4936 u76 76) u84 84),Z7626,Z1413⟩,⟨Z2348,Z5522,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R Z6070 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4512,(R Z7026 u70 70),(R u79 Z742 79)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5051 u76 76),(R Z7730 u94 94),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z5656 u96 96) u106 106),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3451,Z6330,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z6695,(R u65 Z65 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R Z4747 u76 76),(R Z7180 u82 82),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R u40 Z2035 40),(R Z5185 u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2860,Z5779,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z396 88),Z4036,Z6825,(R u88 Z396 88)⟩,⟨Z1324,Z4879,Z7340,Z1324⟩,⟨Z2243,(R (R Z5292 u84 84) u106 106),Z2243,Z2243⟩,⟨Z3093,(R Z5879 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R Z6922 u70 70),(R u15 Z622 15)⟩,⟨Z1490,(R (R Z4980 u76 76) u96 96),Z7648,Z1490⟩,⟨Z2364,Z5550,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z6106,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4552 u96 96),(R Z7047 u82 82),(R u15 Z762 15)⟩,⟨(R u40 Z1830 40),(R Z5072 u84 84),Z7758,(R u40 Z1830 40)⟩,⟨(R u113 Z2622 113),(R Z5689 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R Z6458 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3800,(R Z6727 u70 70),Z159⟩,⟨Z1181,Z4767,(R Z7232 u82 82),Z1181⟩,⟨Z2084,(R Z5227 u84 84),Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z5823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4108 u76 76),Z6845,(R u65 Z450 65)⟩,⟨Z1370,Z4898,Z7361,Z1370⟩,⟨Z2259,(R Z5309 u84 84),Z2259,Z2259⟩,⟨(R u127 Z3165 127),Z5966,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,Z4374,(R Z6977 u70 70),Z682⟩,⟨Z1516,(R (R Z5008 u76 76) u96 96),Z7682,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5577,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6182 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4648,Z7106,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1868 u99 99),Z5114,(R Z7795 u99 99),(R Z1868 u99 99)⟩,⟨Z2671,(R Z5712 u96 96),Z2671,Z2671⟩,⟨Z3566,Z6539,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z6590 u99 99),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z4696,Z7132,(R Z967 u84 84)⟩,⟨(R u38 Z1930 38),Z5149,Z7844,(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),(R Z5740 u96 96),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z6752 u82 82),(R u65 Z232 65)⟩,⟨Z1283,Z4821,(R Z7256 u82 82),Z1283⟩,⟨Z2144,(R Z5254 u84 84),Z2144,Z2144⟩,⟨Z2987,(R Z5843 u106 106),Z2987,Z2987⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4166,Z6881,(R (R Z511 u76 76) u106 106)⟩,⟨Z1401,(R (R Z4923 u76 76) u84 84),(R Z7584 u94 94),Z1401⟩,⟨Z2327,(R (R Z5492 u106 106) u124 124),Z2327,Z2327⟩,⟨Z3211,(R Z6031 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4470 u96 96),(R (R Z7006 u70 70) u99 99),(R (R Z723 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5038 u76 76) u106 106),(R Z7711 u94 94),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z5630 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z6254,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z6667,Z35⟩,⟨(R Z1044 u22 22),(R Z4730 u124 124),Z7164,(R Z1044 u22 22)⟩,⟨(R u40 Z1978 40),(R Z5173 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2826 63),Z5767,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,Z6777,(R u79 Z334 79)⟩,⟨Z1300,(R Z4856 u96 96),(R Z7292 u82 82),Z1300⟩,⟨Z2191,(R Z5272 u84 84),Z2191,Z2191⟩,⟨(R u127 Z3056 127),Z5859,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,(R (R Z4212 u84 84) u96 96),(R (R Z6905 u70 70) u82 82),Z580⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z4964 u76 76) u124 124),(R Z7633 u94 94),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2352,Z5531,Z2352,Z2352⟩,⟨(R u63 Z3239 63),(R Z6082 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4525 u96 96) u106 106),(R Z7030 u70 70),(R u79 Z747 79)⟩,⟨Z1787,(R (R Z5056 u76 76) u124 124),(R Z7738 u99 99),Z1787⟩,⟨(R u49 Z2545 49),(R (R Z5661 u96 96) u124 124),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z6410,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z6707,(R u1 Z91 1)⟩,⟨Z1145,(R Z4751 u84 84),(R Z7185 u82 82),Z1145⟩,⟨(R u40 Z2040 40),Z5189,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2886,Z5783,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z4046,(R Z6829 u94 94),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),(R Z4883 u106 106),(R Z7345 u94 94),(R Z1337 u94 94)⟩,⟨Z2247,(R (R (R Z5296 u84 84) u106 106) u124 124),Z2247,Z2247⟩,⟨Z3097,Z5907,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),(R Z4342 u106 106),(R Z6931 u70 70),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),(R Z4988 u76 76),(R Z7655 u99 99),(R Z1495 u94 94)⟩,⟨(R u38 Z2368 38),(R Z5564 u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),(R Z6134 u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4580,(R Z7051 u82 82),(R u15 Z766 15)⟩,⟨Z1834,Z5094,Z7762,Z1834⟩,⟨(R Z2645 u99 99),Z5694,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3517,Z6490,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3829,Z6732,Z164⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4773 u84 84) u96 96),(R Z7236 u82 82),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2108,(R Z5232 u84 84),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z5827,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z470,(R Z4120 u76 76),(R Z6853 u99 99),Z470⟩,⟨Z1377,Z4902,Z7388,Z1377⟩,⟨Z2263,Z5431,Z2263,Z2263⟩,⟨Z3182,Z5990,Z3182,Z3182⟩⟩,⟨⟨Z689,Z4412,(R Z6981 u70 70),Z689⟩,⟨(R Z1525 u22 22),(R (R Z5014 u76 76) u106 106),Z7686,(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5582 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6195 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4656 u106 106),Z7110,(R Z887 u22 22)⟩,⟨(R u38 Z1873 38),Z5128,Z7808,(R u38 Z1873 38)⟩,⟨(R (R Z2696 u84 84) u114 114),(R Z5716 u96 96),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,⟨Z3578,Z6551,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z6598 u99 99),(R u65 Z20 65)⟩,⟨Z974,(R Z4704 u124 124),Z7136,Z974⟩,⟨(R u38 Z1934 38),Z5153,Z7848,(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),(R (R Z5745 u96 96) u124 124),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R Z6756 u82 82),(R u65 Z239 65)⟩,⟨Z1288,Z4825,(R Z7278 u82 82),Z1288⟩,⟨Z2148,(R (R Z5258 u84 84) u96 96),Z2148,Z2148⟩,⟨Z2991,(R Z5847 u106 106),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z518 15),Z4174,(R Z6885 u70 70),(R u15 Z518 15)⟩,⟨Z1405,(R (R Z4927 u76 76) u84 84),Z7593,Z1405⟩,⟨Z2338,(R Z5508 u124 124),Z2338,Z2338⟩,⟨Z3220,(R Z6042 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R Z7012 u70 70),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5042 u76 76),(R Z7722 u94 94),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R Z5637 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z6275,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z6675,(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R Z4738 u76 76),Z7169,(R u86 Z1051 86)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5177 u106 106),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z2841 127),(R Z5771 u106 106),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4008 u96 96),Z6792,(R u79 Z343 79)⟩,⟨Z1304,(R Z4861 u106 106),Z7299,Z1304⟩,⟨Z2219,(R Z5276 u84 84),Z2219,Z2219⟩,⟨(R u127 Z3063 127),Z5863,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,(R Z4234 u84 84),(R (R Z6909 u70 70) u82 82),Z587⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z4969 u76 76),(R Z7639 u94 94),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u38 Z2356 38),(R Z5538 u96 96),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R Z6087 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4534 u96 96),(R Z7035 u70 70),(R u79 Z751 79)⟩,⟨(R u40 Z1819 40),(R Z5063 u84 84),Z7744,(R u40 Z1819 40)⟩,⟨(R u49 Z2549 49),Z5668,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,Z6430,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z6715 u70 70),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),Z4758,(R (R Z7191 u82 82) u94 94),(R u88 Z1156 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5210 u84 84),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u88 Z2898 88),Z5787,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u76 76),(R Z6835 u94 94),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z4887 u106 106) u124 124),(R Z7351 u94 94),Z1343⟩,⟨Z2251,(R (R Z5301 u84 84) u124 124),Z2251,Z2251⟩,⟨(R u63 Z3140 63),Z5931,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4352,(R Z6959 u70 70),(R u79 Z657 79)⟩,⟨Z1501,(R Z4998 u76 76),Z7673,Z1501⟩,⟨Z2390,(R Z5569 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6150,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4628,Z7058,(R u79 Z793 79)⟩,⟨Z1838,(R Z5104 u96 96),Z7766,Z1838⟩,⟨Z2658,Z5702,Z2658,Z2658⟩,⟨Z3539,(R Z6514 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3848,(R Z6737 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1248,(R Z4778 u84 84),(R (R Z7243 u82 82) u94 94),Z1248⟩,⟨(R Z2130 u106 106),(R (R Z5236 u84 84) u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z5831,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z475,Z4132,Z6861,Z475⟩,⟨Z1388,(R Z4909 u76 76),Z7395,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5451,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3194,Z5998,Z3194,Z3194⟩⟩,⟨⟨Z693,Z4440,(R (R Z6986 u70 70) u94 94),Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5018 u76 76),(R Z7692 u94 94),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u40 Z2465 40),(R Z5586 u124 124),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3323,(R Z6214 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z922,(R Z4664 u106 106),Z7115,Z922⟩,⟨Z1912,Z5135,Z7814,Z1912⟩,⟨(R u49 Z2706 49),(R Z5728 u96 96),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z6559,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6612,(R u65 Z24 65)⟩,⟨Z984,Z4712,Z7150,Z984⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5165 u106 106),Z7852,(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u86 Z2788 86),(R (R Z5750 u96 96) u124 124),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3883,(R Z6762 u82 82),(R Z268 u22 22)⟩,⟨Z1292,(R Z4847 u124 124),(R Z7284 u82 82),Z1292⟩,⟨Z2152,(R (R Z5263 u84 84) u96 96),Z2152,Z2152⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),(R Z5851 u106 106),(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4182 u124 124),(R Z6893 u70 70),(R u79 Z550 79)⟩,⟨Z1409,(R (R Z4932 u76 76) u84 84),Z7611,Z1409⟩,⟨Z2343,Z5518,Z2343,Z2343⟩,⟨(R Z3227 u94 94),(R Z6062 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4500,(R Z7022 u70 70),(R u15 Z735 15)⟩,⟨(R u38 Z1723 38),(R Z5046 u76 76),(R Z7726 u94 94),(R u38 Z1723 38)⟩,⟨(R u113 Z2535 113),(R Z5650 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z6307 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z6684,(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),(R Z4743 u76 76),(R Z7173 u82 82),(R u86 Z1058 86)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5181 u124 124),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z2850 127),Z5775,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,(R Z4024 u106 106),Z6819,Z353⟩,⟨Z1308,(R Z4866 u124 124),(R Z7332 u94 94),Z1308⟩,⟨Z2238,(R Z5288 u84 84),Z2238,Z2238⟩,⟨Z3086,(R Z5869 u124 124),Z3086,Z3086⟩⟩,⟨⟨Z591,(R Z4242 u84 84),(R Z6917 u70 70),Z591⟩,⟨Z1465,(R Z4976 u76 76),(R Z7643 u99 99),Z1465⟩,⟨Z2360,(R Z5544 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z6095 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R Z4542 u96 96),(R Z7041 u82 82),Z758⟩,⟨(R u40 Z1824 40),(R Z5068 u84 84),Z7754,(R u40 Z1824 40)⟩,⟨(R u49 Z2597 49),Z5683,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z6443,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3774,(R Z6721 u70 70),(R Z139 u99 99)⟩,⟨(R u88 Z1162 88),Z4763,(R Z7223 u82 82),(R u88 Z1162 88)⟩,⟨(R u40 Z2048 40),(R Z5222 u84 84),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2912,(R Z5819 u106 106),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u76 76) u106 106),(R Z6839 u99 99),(R u65 Z441 65)⟩,⟨Z1356,(R Z4892 u124 124),Z7357,Z1356⟩,⟨Z2255,(R (R Z5305 u84 84) u124 124),Z2255,Z2255⟩,⟨(R u127 Z3154 127),(R Z5955 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4360,(R Z6972 u70 70),Z669⟩,⟨Z1507,(R (R Z5002 u76 76) u96 96),Z7678,Z1507⟩,⟨(R (R Z2399 u102 102) u106 106),Z5573,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6163,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4638,Z7067,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1864,Z5109,(R Z7788 u99 99),Z1864⟩,⟨Z2666,(R Z5707 u124 124),Z2666,Z2666⟩,⟨Z3553,(R Z6527 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3859,Z6742,(R (R Z193 u76 76) u84 84)⟩,⟨Z1260,(R (R Z4782 u84 84) u124 124),(R (R Z7247 u82 82) u94 94),Z1260⟩,⟨Z2135,(R Z5243 u84 84),Z2135,Z2135⟩,⟨Z2965,(R Z5835 u124 124),Z2965,Z2965⟩⟩,⟨⟨Z484,Z4142,Z6873,Z484⟩,⟨Z1393,(R (R Z4914 u76 76) u106 106),Z7431,Z1393⟩,⟨Z2295,(R Z5466 u106 106),Z2295,Z2295⟩,⟨Z3198,Z6018,Z3198,Z3198⟩⟩,⟨⟨Z697,Z4452,(R (R Z6990 u70 70) u94 94),Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5030 u76 76),(R Z7696 u94 94),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u104 104),(R Z5598 u96 96),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3351,(R Z6226 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z941,Z4674,(R (R Z7119 u94 94) u99 99),Z941⟩,⟨(R Z1920 u102 102),(R Z5140 u96 96),Z7833,(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z5732 u96 96) u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z6567,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z6583 u99 99),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z4688 u124 124),(R Z7127 u94 94),(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5145 u96 96),Z7841,(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2738 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3866,Z6747,(R u1 Z207 1)⟩,⟨Z1274,Z4818,(R Z7253 u82 82),Z1274⟩,⟨Z2141,(R Z5250 u84 84),Z2141,Z2141⟩,⟨Z2979,(R Z5840 u106 106),Z2979,Z2979⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4160,Z6878,(R (R Z508 u76 76) u106 106)⟩,⟨Z1398,(R (R Z4919 u76 76) u124 124),(R Z7567 u94 94),Z1398⟩,⟨Z2319,(R Z5488 u106 106),Z2319,Z2319⟩,⟨Z3203,Z6027,Z3203,Z3203⟩⟩,⟨⟨(R Z720 u94 94),(R Z4464 u124 124),(R Z6998 u70 70),(R Z720 u94 94)⟩,⟨Z1629,(R Z5035 u76 76),(R Z7708 u94 94),Z1629⟩,⟨(R u49 Z2509 49),Z5612,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6246,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,Z6654,(R u65 Z31 65)⟩,⟨Z1023,(R Z4724 u124 124),Z7161,Z1023⟩,⟨(R u38 Z1943 38),(R Z5170 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2814 63),Z5763,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,Z6774,(R u15 Z320 15)⟩,⟨Z1297,(R Z4853 u96 96),(R Z7289 u82 82),Z1297⟩,⟨Z2158,(R Z5269 u84 84),Z2158,Z2158⟩,⟨(R u63 Z3024 63),Z5856,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4206 u84 84),(R Z6899 u70 70),(R Z562 u76 76)⟩,⟨Z1414,(R Z4954 u76 76),Z7629,Z1414⟩,⟨Z2349,Z5528,Z2349,Z2349⟩,⟨(R u63 Z3235 63),(R Z6071 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4516 u96 96),(R Z7027 u70 70),(R u79 Z743 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5052 u76 76) u124 124),(R Z7731 u94 94),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u49 Z2542 49),(R Z5657 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z6331,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,Z6699,(R u65 Z70 65)⟩,⟨Z1129,(R Z4748 u76 76),(R Z7182 u82 82),Z1129⟩,⟨(R u40 Z2036 40),Z5186,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2871 40),Z5780,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4038,Z6826,(R (R Z401 u70 70) u104 104)⟩,⟨Z1330,Z4880,Z7341,Z1330⟩,⟨Z2244,(R (R Z5293 u84 84) u106 106),Z2244,Z2244⟩,⟨Z3094,Z5883,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),(R Z4326 u96 96),(R Z6924 u70 70),(R u15 Z634 15)⟩,⟨Z1491,(R Z4981 u76 76),Z7649,Z1491⟩,⟨(R u38 Z2365 38),(R Z5559 u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R Z6127 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4562 u106 106),(R Z7048 u82 82),(R u15 Z763 15)⟩,⟨(R u40 Z1831 40),Z5088,Z7759,(R u40 Z1831 40)⟩,⟨(R u113 Z2624 113),(R Z5690 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z6470,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R Z6728 u70 70),Z160⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4770 u84 84),(R Z7233 u82 82),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2104,(R (R Z5228 u84 84) u106 106),Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z5824,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4110 u76 76),Z6846,(R u65 Z452 65)⟩,⟨Z1371,(R Z4899 u124 124),Z7371,Z1371⟩,⟨Z2260,(R (R Z5310 u84 84) u124 124),Z2260,Z2260⟩,⟨(R u127 Z3166 127),Z5970,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z683,(R Z4378 u96 96),(R Z6978 u70 70),Z683⟩,⟨Z1519,(R (R Z5009 u76 76) u96 96),Z7683,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5578,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6186 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4650 u106 106),(R Z7107 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5115,Z7803,(R (R Z1869 u99 99) u104 104)⟩,⟨Z2679,(R Z5713 u96 96),Z2679,Z2679⟩,⟨Z3572,Z6546,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z6591 u99 99),(R u1 Z12 1)⟩,⟨Z969,Z4700,Z7133,Z969⟩,⟨(R u38 Z1931 38),(R Z5150 u106 106),Z7845,(R u38 Z1931 38)⟩,⟨(R u113 Z2745 113),(R (R Z5741 u96 96) u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z6753 u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1285,Z4822,(R (R Z7262 u82 82) u99 99),Z1285⟩,⟨Z2145,(R Z5255 u84 84),Z2145,Z2145⟩,⟨Z2988,(R Z5844 u106 106),Z2988,Z2988⟩⟩,⟨⟨Z512,Z4168,Z6882,Z512⟩,⟨Z1402,(R (R Z4924 u76 76) u84 84),(R Z7585 u94 94),Z1402⟩,⟨Z2328,Z5499,Z2328,Z2328⟩,⟨Z3214,(R (R Z6034 u70 70) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),(R Z4472 u96 96),(R (R Z7007 u70 70) u99 99),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5039 u76 76) u106 106),(R Z7718 u94 94),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z5631,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,Z6255,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z6670,(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R Z4733 u76 76),Z7165,(R Z1045 u22 22)⟩,⟨(R u40 Z1983 40),(R Z5174 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2834 127),(R Z5768 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,Z6778,(R u79 Z335 79)⟩,⟨Z1301,(R (R Z4857 u96 96) u124 124),Z7295,Z1301⟩,⟨Z2212,(R Z5273 u84 84),Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z5860 u124 124),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,(R Z4214 u84 84),(R (R (R Z6906 u70 70) u82 82) u94 94),Z581⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z4966 u76 76),(R (R Z7634 u94 94) u99 99),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u38 Z2353 38),(R Z5532 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3241 63),(R Z6083 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4526 u96 96) u106 106),(R Z7031 u70 70),(R u79 Z748 79)⟩,⟨Z1788,(R Z5059 u84 84),(R Z7740 u99 99),Z1788⟩,⟨(R u49 Z2546 49),(R Z5662 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z6411,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z6711,(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),Z4754,(R Z7186 u82 82),(R Z1150 u24 24)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5190 u124 124),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u88 Z2889 88),(R Z5784 u124 124),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z420 1),Z4048,(R (R Z6830 u94 94) u99 99),(R u1 Z420 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4884 u106 106),(R Z7348 u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2248,(R (R Z5297 u84 84) u106 106),Z2248,Z2248⟩,⟨Z3124,(R Z5911 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4344 u106 106),(R Z6934 u70 70),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),(R (R Z4989 u76 76) u124 124),(R Z7657 u99 99),(R Z1496 u94 94)⟩,⟨Z2377,Z5565,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z6135 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4582 u124 124),(R Z7052 u82 82),(R u15 Z768 15)⟩,⟨(R u40 Z1835 40),(R Z5095 u106 106),Z7763,(R u40 Z1835 40)⟩,⟨Z2647,Z5695,Z2647,Z2647⟩,⟨Z3521,(R Z6494 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z165,Z3830,Z6733,Z165⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4774 u84 84),(R Z7237 u82 82),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2109,(R (R Z5233 u84 84) u124 124),Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z5828,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z471,(R Z4122 u84 84),(R Z6854 u99 99),Z471⟩,⟨Z1381,(R Z4903 u124 124),Z7389,Z1381⟩,⟨Z2264,(R Z5436 u106 106),Z2264,Z2264⟩,⟨Z3186,Z5991,Z3186,Z3186⟩⟩,⟨⟨Z690,Z4418,(R (R Z6982 u70 70) u94 94),Z690⟩,⟨(R Z1526 u22 22),(R Z5015 u76 76),Z7687,(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5583,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z6199 u82 82) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z888,(R Z4658 u106 106),Z7112,Z888⟩,⟨(R u38 Z1874 38),(R Z5131 u106 106),Z7810,(R u38 Z1874 38)⟩,⟨(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R Z5725 u96 96) u106 106),(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R (R Z2697 u84 84) u114 114) u124 124)⟩,⟨Z3579,Z6554,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z6599 u99 99),(R u65 Z21 65)⟩,⟨Z978,Z4706,(R Z7143 u99 99),Z978⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5154,Z7849,(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2775 u22 22),(R Z5747 u96 96),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z244 u70 70),Z3880,(R Z6759 u82 82),(R Z244 u70 70)⟩,⟨Z1289,(R Z4827 u96 96),(R Z7279 u82 82),Z1289⟩,⟨Z2149,(R (R Z5260 u84 84) u96 96),Z2149,Z2149⟩,⟨Z2998,(R (R Z5848 u106 106) u124 124),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z519 15),Z4176,(R Z6889 u70 70),(R u15 Z519 15)⟩,⟨Z1406,(R (R Z4929 u76 76) u84 84),Z7596,Z1406⟩,⟨Z2339,Z5509,Z2339,Z2339⟩,⟨Z3224,(R Z6050 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R Z7013 u70 70),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5043 u76 76),(R Z7723 u94 94),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z5643,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z6282,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z6679,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R Z4739 u76 76),Z7170,(R u86 Z1052 86)⟩,⟨(R Z2027 u104 104),Z5178,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z5772 u106 106) u124 124),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,Z6815,(R u79 Z344 79)⟩,⟨Z1305,Z4863,(R Z7321 u94 94),Z1305⟩,⟨Z2225,(R (R Z5285 u84 84) u106 106),Z2225,Z2225⟩,⟨Z3073,(R Z5864 u124 124),Z3073,Z3073⟩⟩,⟨⟨Z588,(R Z4236 u84 84),(R (R Z6913 u70 70) u82 82),Z588⟩,⟨Z1447,(R (R Z4972 u76 76) u106 106),(R Z7640 u94 94),Z1447⟩,⟨(R u38 Z2357 38),(R Z5539 u96 96),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z6090 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4536 u96 96),(R Z7036 u70 70),(R u79 Z752 79)⟩,⟨Z1821,(R Z5065 u84 84),Z7745,Z1821⟩,⟨(R u49 Z2550 49),Z5669,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,Z6434,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z6716 u70 70),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),Z4760,(R Z7215 u82 82),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z5211 u84 84) u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u88 Z2900 88),(R Z5788 u124 124),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),(R Z6836 u94 94),(R u65 Z434 65)⟩,⟨Z1349,Z4889,(R Z7352 u94 94),Z1349⟩,⟨Z2252,(R Z5302 u84 84),Z2252,Z2252⟩,⟨(R u127 Z3151 127),Z5939,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4354,(R Z6968 u70 70),(R u79 Z658 79)⟩,⟨Z1503,(R Z4999 u76 76),Z7674,Z1503⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5570 u106 106) u124 124),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),Z6151,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4632,Z7062,(R (R Z810 u76 76) u96 96)⟩,⟨Z1858,Z5105,Z7767,Z1858⟩,⟨Z2662,Z5704,Z2662,Z2662⟩,⟨Z3540,(R Z6519 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3849,Z6738,(R Z190 u84 84)⟩,⟨Z1256,(R Z4779 u84 84),(R (R Z7244 u82 82) u94 94),Z1256⟩,⟨(R Z2131 u106 106),(R Z5237 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z5832,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z478,Z4134,Z6862,Z478⟩,⟨Z1389,(R (R Z4910 u76 76) u96 96),Z7396,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5457 u96 96) u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3195,Z6006,Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4444 u106 106),(R (R Z6987 u70 70) u94 94),Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5019 u76 76) u124 124),(R Z7693 u94 94),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R Z5587 u96 96),Z2477,Z2477⟩,⟨Z3324,(R Z6219 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z923,(R (R Z4666 u106 106) u124 124),Z7116,Z923⟩,⟨Z1917,(R Z5136 u124 124),Z7815,Z1917⟩,⟨(R u49 Z2707 49),(R Z5729 u96 96),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3601,Z6562,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z6615,(R u65 Z25 65)⟩,⟨Z985,(R Z4714 u124 124),Z7151,Z985⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5166,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u86 Z2794 86),(R Z5751 u96 96),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z300,Z3885,(R Z6763 u82 82),Z300⟩,⟨Z1293,Z4848,(R Z7285 u82 82),Z1293⟩,⟨Z2153,(R (R Z5264 u84 84) u96 96),Z2153,Z2153⟩,⟨(R (R Z3016 u106 106) u114 114),(R (R Z5852 u106 106) u124 124),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4184 u124 124),(R Z6895 u70 70),(R u79 Z551 79)⟩,⟨Z1410,(R (R Z4933 u76 76) u84 84),Z7619,Z1410⟩,⟨Z2344,(R Z5519 u124 124),Z2344,Z2344⟩,⟨(R Z3228 u94 94),(R Z6063 u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),Z4502,(R Z7023 u70 70),(R u15 Z737 15)⟩,⟨(R u38 Z1729 38),(R Z5047 u76 76),(R Z7727 u94 94),(R u38 Z1729 38)⟩,⟨(R u113 Z2536 113),(R Z5652 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z6310,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z6686,(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R (R Z4744 u76 76) u106 106),(R Z7176 u82 82),(R u86 Z1059 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5182,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z2852 127),Z5776,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4030,(R Z6820 u99 99),(R u40 Z366 40)⟩,⟨Z1311,Z4867,Z7333,Z1311⟩,⟨(R Z2240 u99 99),(R Z5289 u84 84),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3087,Z5870,Z3087,Z3087⟩⟩,⟨⟨Z618,(R (R Z4246 u84 84) u124 124),(R Z6919 u70 70),Z618⟩,⟨Z1469,(R (R Z4977 u76 76) u124 124),Z7644,Z1469⟩,⟨Z2361,Z5547,Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z6098 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4544 u96 96),(R (R Z7042 u82 82) u94 94),(R u15 Z759 15)⟩,⟨(R u40 Z1825 40),(R Z5069 u84 84),Z7755,(R u40 Z1825 40)⟩,⟨(R u49 Z2598 49),Z5684,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z6446,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R (R Z6722 u70 70) u99 99),Z141⟩,⟨Z1167,Z4764,(R Z7226 u82 82),Z1167⟩,⟨(R u40 Z2049 40),(R Z5223 u84 84),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u49 Z2920 49),(R Z5820 u106 106),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),Z6840,(R u65 Z446 65)⟩,⟨Z1364,Z4893,Z7358,Z1364⟩,⟨Z2256,(R Z5306 u84 84),Z2256,Z2256⟩,⟨(R u127 Z3162 127),Z5958,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4362 u124 124),(R (R Z6973 u70 70) u99 99),Z671⟩,⟨Z1510,(R (R Z5004 u76 76) u96 96),Z7679,Z1510⟩,⟨(R (R Z2400 u102 102) u106 106),Z5574,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z6166,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4640,Z7095,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5111,(R Z7790 u99 99),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2667,(R Z5709 u96 96),Z2667,Z2667⟩,⟨Z3557,(R Z6534 u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z6743,Z194⟩,⟨Z1262,(R Z4783 u84 84),(R (R Z7248 u82 82) u99 99),Z1262⟩,⟨Z2137,(R Z5244 u84 84),Z2137,Z2137⟩,⟨Z2966,Z5836,Z2966,Z2966⟩⟩,⟨⟨Z491,(R Z4146 u96 96),Z6874,Z491⟩,⟨Z1394,(R Z4915 u76 76),(R Z7439 u94 94),Z1394⟩,⟨Z2314,Z5470,Z2314,Z2314⟩,⟨Z3199,Z6019,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4454,(R Z6993 u70 70),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5031 u76 76),(R (R Z7700 u94 94) u99 99),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2502 u104 104),(R Z5603 u96 96),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3352,(R Z6227 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z943,Z4676,(R Z7123 u94 94),Z943⟩,⟨(R Z1922 u102 102),(R (R Z5141 u96 96) u106 106),Z7835,(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R (R Z5733 u96 96) u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z6570 u99 99),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z6586 u99 99),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),Z4692,Z7129,(R Z965 u84 84)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z5146 u96 96) u124 124),Z7842,(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2739 113),(R Z5738 u96 96),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3868,(R Z6748 u82 82),(R u1 Z211 1)⟩,⟨Z1280,(R Z4819 u106 106),(R Z7254 u82 82),Z1280⟩,⟨Z2142,(R (R Z5251 u84 84) u106 106),Z2142,Z2142⟩,⟨Z2981,(R (R Z5841 u106 106) u124 124),Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4162 u106 106),Z6879,(R (R Z509 u76 76) u106 106)⟩,⟨Z1399,(R Z4920 u76 76),Z7575,Z1399⟩,⟨Z2321,(R Z5490 u106 106),Z2321,Z2321⟩,⟨Z3208,Z6028,Z3208,Z3208⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4466,(R Z6999 u70 70),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5036 u76 76) u106 106),(R Z7709 u94 94),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),Z5614,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z6250 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z6655,(R u65 Z32 65)⟩,⟨Z1037,Z4726,Z7162,Z1037⟩,⟨(R u38 Z1944 38),Z5171,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2815 63),Z5764,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),Z6775,(R u79 Z328 79)⟩,⟨Z1298,(R Z4854 u96 96),(R Z7290 u82 82),Z1298⟩,⟨Z2159,(R (R Z5270 u84 84) u106 106),Z2159,Z2159⟩,⟨(R u63 Z3025 63),Z5857,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z568,(R Z4208 u84 84),(R Z6900 u70 70),Z568⟩,⟨Z1416,(R (R Z4955 u76 76) u96 96),Z7631,Z1416⟩,⟨(R u38 Z2350 38),Z5529,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),(R Z6078 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4522 u96 96),(R Z7028 u70 70),(R u79 Z744 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R Z5054 u76 76) u124 124),(R Z7732 u94 94),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2543 49),(R Z5659 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,Z6338,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3756,Z6702,(R (R Z87 u70 70) u82 82)⟩,⟨Z1141,(R (R Z4749 u76 76) u124 124),(R Z7183 u82 82),Z1141⟩,⟨(R u40 Z2038 40),Z5187,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2876 40),(R Z5781 u124 124),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z406,Z4040,Z6827,Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4881 u124 124),Z7342,(R (R Z1335 u82 82) u94 94)⟩,⟨Z2245,(R (R Z5294 u84 84) u106 106),Z2245,Z2245⟩,⟨Z3095,Z5895,Z3095,Z3095⟩⟩,⟨⟨Z643,(R Z4328 u96 96),(R Z6928 u70 70),Z643⟩,⟨Z1493,(R Z4983 u76 76),Z7650,Z1493⟩,⟨(R u38 Z2366 38),Z5562,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),Z6130,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4574,(R Z7049 u82 82),(R u15 Z764 15)⟩,⟨Z1832,Z5090,Z7760,Z1832⟩,⟨(R u113 Z2633 113),(R (R Z5691 u106 106) u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,Z6478,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3823,(R Z6729 u70 70),Z161⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4771 u84 84),(R Z7234 u82 82),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2105,(R Z5229 u84 84),Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z5825,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,(R Z4112 u76 76),Z6847,Z455⟩,⟨Z1375,Z4900,Z7375,Z1375⟩,⟨Z2261,(R Z5311 u84 84),Z2261,Z2261⟩,⟨Z3175,Z5978,Z3175,Z3175⟩⟩,⟨⟨Z685,Z4406,(R Z6979 u70 70),Z685⟩,⟨(R Z1521 u22 22),(R (R (R Z5010 u76 76) u96 96) u124 124),Z7684,(R Z1521 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5579 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R (R Z6190 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z885 u22 22),(R Z4652 u106 106),Z7108,(R Z885 u22 22)⟩,⟨(R Z1870 u104 104),Z5121,Z7804,(R Z1870 u104 104)⟩,⟨(R (R Z2694 u114 114) u124 124),(R Z5714 u96 96),(R (R Z2694 u114 114) u124 124),(R (R Z2694 u114 114) u124 124)⟩,⟨Z3575,Z6547,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z6594 u99 99),(R u1 Z18 1)⟩,⟨Z972,(R Z4701 u124 124),Z7134,Z972⟩,⟨(R u38 Z1932 38),Z5151,Z7846,(R u38 Z1932 38)⟩,⟨Z2750,(R Z5742 u96 96),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R Z6754 u82 82),(R u65 Z237 65)⟩,⟨Z1286,Z4823,(R Z7268 u82 82),Z1286⟩,⟨Z2146,(R (R Z5256 u84 84) u124 124),Z2146,Z2146⟩,⟨Z2989,(R (R Z5845 u106 106) u124 124),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z513 15),Z4170,Z6883,(R u15 Z513 15)⟩,⟨Z1403,(R (R Z4925 u76 76) u84 84),(R Z7586 u94 94),Z1403⟩,⟨Z2329,(R Z5501 u124 124),Z2329,Z2329⟩,⟨Z3215,(R (R Z6035 u70 70) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R Z7010 u70 70),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z7719 u94 94),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5634 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z6270,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z6671,(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z4734 u76 76) u84 84),Z7166,(R Z1046 u22 22)⟩,⟨Z2019,(R Z5175 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2837 127),(R Z5769 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,Z6783,(R u79 Z340 79)⟩,⟨Z1302,(R Z4858 u96 96),(R Z7296 u94 94),Z1302⟩,⟨Z2214,(R Z5274 u84 84),Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z5861,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R Z4224 u84 84),(R (R Z6907 u70 70) u82 82),Z585⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z4967 u76 76),(R Z7637 u94 94),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2354,(R Z5534 u96 96),Z2354,Z2354⟩,⟨(R u63 Z3242 63),(R Z6084 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4528 u96 96) u106 106),(R Z7032 u70 70),(R u79 Z749 79)⟩,⟨Z1789,(R Z5061 u84 84),Z7742,Z1789⟩,⟨(R u49 Z2547 49),Z5664,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R Z6414 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z6713 u70 70),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z4756,(R Z7187 u82 82),(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5191,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u88 Z2892 88),Z5785,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4050 u76 76),(R Z6831 u94 94),(R u1 Z423 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4885 u106 106),(R Z7349 u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2249,(R Z5299 u84 84),Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z5915,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R (R Z6935 u70 70) u94 94),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),(R (R Z4991 u76 76) u96 96),Z7663,(R Z1497 u94 94)⟩,⟨Z2378,(R Z5566 u106 106),Z2378,Z2378⟩,⟨Z3264,Z6139,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z4588,Z7056,(R u79 Z786 79)⟩,⟨(R u40 Z1836 40),Z5102,Z7764,(R u40 Z1836 40)⟩,⟨Z2652,Z5699,Z2652,Z2652⟩,⟨Z3522,(R Z6495 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z174,Z3832,Z6735,Z174⟩,⟨Z1235,(R Z4776 u84 84),(R (R Z7238 u82 82) u94 94),Z1235⟩,⟨Z2121,(R Z5234 u84 84),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z5829,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,(R Z4124 u84 84),(R Z6855 u99 99),Z472⟩,⟨Z1382,(R (R Z4904 u76 76) u84 84),Z7390,Z1382⟩,⟨Z2273,(R Z5443 u96 96),Z2273,Z2273⟩,⟨Z3190,(R Z5994 u99 99),Z3190,Z3190⟩⟩,⟨⟨Z691,(R Z4426 u96 96),(R (R (R Z6983 u70 70) u94 94) u99 99),Z691⟩,⟨Z1553,(R Z5016 u76 76),(R (R Z7688 u94 94) u99 99),Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5584 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z6203 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z889 u22 22),(R Z4660 u106 106),Z7113,(R Z889 u22 22)⟩,⟨Z1897,Z5132,Z7811,Z1897⟩,⟨(R (R (R Z2699 u84 84) u114 114) u124 124),(R Z5726 u96 96),(R (R (R Z2699 u84 84) u114 114) u124 124),(R (R (R Z2699 u84 84) u114 114) u124 124)⟩,⟨Z3585,Z6555,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z6610,(R u65 Z22 65)⟩,⟨Z979,Z4708,(R Z7144 u99 99),Z979⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5155 u124 124),Z7850,(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2781,(R (R Z5748 u96 96) u124 124),Z2781,Z2781⟩⟩,⟨⟨(R u38 Z256 38),Z3881,(R Z6760 u82 82),(R u38 Z256 38)⟩,⟨Z1290,(R Z4836 u124 124),(R Z7282 u82 82),Z1290⟩,⟨Z2150,(R (R (R Z5261 u84 84) u96 96) u106 106),Z2150,Z2150⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),(R Z5849 u106 106),(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4178,(R (R Z6890 u70 70) u94 94),(R u15 Z524 15)⟩,⟨Z1407,(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z7604 u99 99),Z1407⟩,⟨Z2340,(R Z5510 u96 96),Z2340,Z2340⟩,⟨(R Z3225 u94 94),(R Z6054 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z733 15),Z4496,(R Z7014 u70 70),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5044 u76 76),(R Z7724 u94 94),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),(R Z5645 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,Z6286,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z6682,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R (R Z4740 u76 76) u96 96),Z7171,(R u86 Z1053 86)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5179,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u127 Z2847 127),(R Z5773 u106 106),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,Z6817,(R u79 Z346 79)⟩,⟨Z1306,Z4864,Z7324,Z1306⟩,⟨(R Z2236 u99 99),(R Z5286 u84 84),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3082,Z5865,Z3082,Z3082⟩⟩,⟨⟨Z589,(R Z4238 u84 84),(R (R Z6914 u70 70) u82 82),Z589⟩,⟨Z1452,(R Z4973 u76 76),(R Z7641 u94 94),Z1452⟩,⟨Z2358,(R (R Z5540 u96 96) u124 124),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z6091 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4538 u96 96),(R Z7037 u82 82),(R u79 Z754 79)⟩,⟨Z1822,(R (R Z5066 u84 84) u106 106),Z7746,Z1822⟩,⟨(R u49 Z2551 49),(R Z5670 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,Z6438,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z6719 u70 70),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z4761 u106 106),(R (R Z7216 u82 82) u94 94),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R Z5215 u84 84) u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u88 Z2903 88),(R Z5817 u106 106),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4080 u76 76) u96 96),(R Z6837 u94 94),(R u65 Z437 65)⟩,⟨Z1350,Z4890,Z7354,Z1350⟩,⟨Z2253,(R Z5303 u84 84),Z2253,Z2253⟩,⟨(R u127 Z3152 127),Z5947,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,(R Z6970 u70 70),(R u79 Z659 79)⟩,⟨Z1504,(R (R Z5000 u76 76) u124 124),Z7675,Z1504⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5571 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z6155,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z811,Z4634,Z7064,Z811⟩,⟨Z1859,Z5107,Z7768,Z1859⟩,⟨Z2664,(R Z5705 u124 124),Z2664,Z2664⟩,⟨Z3542,(R Z6522 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3854,(R Z6739 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨Z1257,(R Z4780 u84 84),(R (R Z7245 u82 82) u94 94),Z1257⟩,⟨(R Z2133 u106 106),(R Z5241 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R Z5833 u124 124),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z480,Z4138,Z6869,Z480⟩,⟨Z1390,(R Z4911 u76 76),(R Z7412 u94 94),Z1390⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5462 u96 96) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3196,Z6011,Z3196,Z3196⟩⟩,⟨⟨Z695,Z4448,(R (R Z6988 u70 70) u94 94),Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5020 u76 76),(R Z7694 u94 94),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2492,Z5595,Z2492,Z2492⟩,⟨Z3325,(R Z6222 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z934,(R (R Z4668 u106 106) u124 124),Z7117,Z934⟩,⟨(R Z1918 u102 102),Z5137,Z7816,(R Z1918 u102 102)⟩,⟨(R u49 Z2713 49),(R (R Z5730 u96 96) u124 124),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3602,Z6563,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,Z6618,(R u65 Z26 65)⟩,⟨Z986,(R Z4716 u124 124),Z7158,Z986⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5167,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z5752 u96 96) u124 124),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u15 Z305 15),Z3886,Z6767,(R u15 Z305 15)⟩,⟨Z1294,(R Z4849 u96 96),(R Z7286 u82 82),Z1294⟩,⟨Z2154,(R (R Z5265 u84 84) u96 96),Z2154,Z2154⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),Z5853,(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R Z6896 u70 70),(R u79 Z555 79)⟩,⟨Z1411,(R (R Z4934 u76 76) u84 84),Z7622,Z1411⟩,⟨Z2345,Z5520,Z2345,Z2345⟩,⟨(R Z3229 u94 94),(R (R Z6066 u70 70) u99 99),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),Z4504,(R Z7024 u70 70),(R u15 Z739 15)⟩,⟨Z1736,(R Z5048 u76 76),(R Z7728 u94 94),Z1736⟩,⟨(R u113 Z2537 113),(R Z5653 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3439,Z6311,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z6687,(R u1 Z45 1)⟩,⟨Z1075,(R Z4745 u76 76),(R (R Z7177 u82 82) u94 94),Z1075⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5183,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2855,(R Z5777 u124 124),Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),Z4032,Z6823,(R Z374 u24 24)⟩,⟨Z1317,(R Z4876 u106 106),Z7337,Z1317⟩,⟨(R Z2241 u99 99),(R (R Z5290 u84 84) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3091,(R Z5872 u124 124),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z620 15),(R Z4250 u84 84),(R Z6920 u70 70),(R u15 Z620 15)⟩,⟨Z1470,(R Z4978 u76 76),Z7646,Z1470⟩,⟨(R u38 Z2362 38),Z5548,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),(R Z6099 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4548 u96 96) u124 124),(R Z7043 u82 82),(R u15 Z760 15)⟩,⟨Z1828,(R Z5070 u84 84),Z7756,Z1828⟩,⟨(R u49 Z2610 49),(R Z5685 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z6450 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R Z6723 u70 70),Z152⟩,⟨Z1168,Z4765,(R (R Z7227 u82 82) u94 94),Z1168⟩,⟨(R u40 Z2050 40),(R (R Z5224 u84 84) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2921 49),(R (R Z5821 u106 106) u124 124),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),Z6842,(R u65 Z447 65)⟩,⟨Z1366,Z4894,Z7359,Z1366⟩,⟨Z2257,(R Z5307 u84 84),Z2257,Z2257⟩,⟨(R u127 Z3163 127),Z5959,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4366,(R Z6974 u70 70),Z676⟩,⟨Z1512,(R (R (R Z5005 u76 76) u96 96) u106 106),Z7680,Z1512⟩,⟨Z2401,(R Z5575 u124 124),Z2401,Z2401⟩,⟨(R u63 Z3272 63),Z6167,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4644 u124 124),(R Z7096 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5112,(R Z7792 u99 99),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2668,(R (R Z5710 u96 96) u106 106),Z2668,Z2668⟩,⟨Z3559,(R Z6535 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3861,Z6744,(R u1 Z199 1)⟩,⟨Z1264,(R Z4806 u106 106),(R Z7249 u82 82),Z1264⟩,⟨Z2138,(R (R Z5245 u84 84) u124 124),Z2138,Z2138⟩,⟨Z2968,(R Z5837 u124 124),Z2968,Z2968⟩⟩,⟨⟨Z502,(R Z4148 u96 96),Z6875,Z502⟩,⟨Z1395,(R Z4916 u76 76),(R Z7441 u94 94),Z1395⟩,⟨Z2316,Z5472,Z2316,Z2316⟩,⟨Z3200,Z6022,Z3200,Z3200⟩⟩,⟨⟨Z710,Z4456,(R Z6995 u70 70),Z710⟩,⟨Z1619,(R Z5032 u76 76),(R (R Z7702 u94 94) u99 99),Z1619⟩,⟨Z2503,(R Z5605 u96 96),Z2503,Z2503⟩,⟨Z3357,(R Z6231 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z960,Z4678,(R Z7124 u94 94),Z960⟩,⟨Z1923,(R Z5142 u96 96),Z7836,Z1923⟩,⟨(R u113 Z2731 113),(R (R Z5734 u96 96) u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R Z6571 u99 99),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36205 ok36205)
