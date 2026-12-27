import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 134151559610406) (lf 57349)) (node (lf 10920940896786378424328) (lf 900822184887795736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 5302231113) (lf 109963242962996) (lf 5302231113) (lf 5302231113)) (node (lf 8121147447) (lf 7969660047360073564168) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 109962102112300) (lf 115461069619256) (lf 11476787339)) (node (lf 64325255864357) (lf 100066027552796) (lf 64325255864357) (lf 64325255864357)) (node (lf 136354006221000) (lf 7600977402648716738632) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719085) (lf 9932275724) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 117660831105108) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 1116992771199516712) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 860288693024784392) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 6272631656766815633428) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 9150503874056812068880) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 918836583665713196) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091597) (lf 12348809272) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 765702101304426532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 13087408144) (lf 11408998442) (lf 1204359)) (node (lf 59926403964941) (lf 1117002666804314136) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 7527136373262611120182) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 6272640657369000624136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017453136398098436) (lf 900827139937992756) (lf 573500) (lf 81000834017453136398098436)) (node (lf 134702322458773) (lf 9298059818845317169180) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407855771) (lf 8855365009061525962828) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 765703198936973324) (lf 2105595) (lf 2105595))) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 855786745484361882) (lf 981894675969933352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986815079) (lf 1826828) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 7969759133148945661972) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 1080949679992307736) (lf 2214830097) (lf 2214830097)) (node (lf 14497161352) (lf 927853678659469356) (lf 14497161352) (lf 14497161352)) (node (lf 16175194319) (lf 129757338239036) (lf 16175194319) (lf 16175194319)) (node (lf 3490133) (lf 828752498369429540) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 878301993364799516) (lf 1062942977796128810) (lf 11074084997)) (node (lf 16107700368) (lf 85764860084252) (lf 16107700368) (lf 16107700368)) (node (lf 64327135158293) (lf 136351656640566) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 101164197019656) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1099008059235991612) (lf 1204243)) (node (lf 135802102669479) (lf 100059182366760) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 119860592590926) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 101159767834636) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 837748699420753936) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977629) (lf 14630469672) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751488355205487591464) (lf 1004400584444756004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359023) (lf 945837291111677972) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 105557411594264) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 16643981356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 852063) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 11006705700) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760605864921497911300) (lf 107215269134376) (lf 120958225186866) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 918820090991181852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 136351925076026) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 9127657480) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801155093) (lf 963880284506996808) (lf 120960775323736) (lf 46732801155093)) (node (lf 66524816023607) (lf 837768490630152232) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 136354072559706) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 13556596748) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084564) (lf 918813493921431568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 918833285130780716) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 860288695306485802) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 9003001981259928535060) (lf 3359035) (lf 3359035))) (node (node (lf 100066766635142) (lf 900818886352863256) (lf 100066766635142) (lf 100066766635142)) (node (lf 129757137707210) (lf 688174) (lf 129757137707210) (lf 129757137707210)) (node (lf 112434528969722038816768052) (lf 738665108095467528) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3277173) (lf 8707628905994274553894) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 990883184466690086) (lf 548869)) (node (lf 58827831894059) (lf 1116994970222805016) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302198289) (lf 112162266251316) (lf 5302198289) (lf 5302198289)) (node (lf 16712130775) (lf 6125057697579801018376) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624500363) (lf 1335340) (lf 129754720993336) (lf 13624500363)) (node (lf 64325524299797) (lf 9150422815860589019164) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 113263120072776) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975724) (lf 747687700647411724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 981902379597906006) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475188) (lf 12482723880) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876069) (lf 14966390792) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 7969732111551181389844) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 105558753935404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994218402152652) (lf 105015709335608) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342663) (lf 8707628904894762926116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 107215269134360) (lf 990885382684377130) (lf 1597579)) (node (lf 59927477723149) (lf 1080976068271767576) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 109963377180726) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 8117315064743311228936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 1080971125033140276) (lf 14764703804) (lf 5301985295)) (node (lf 9002839869819446395028) (lf 10469670940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 1117004865827668044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 91266444738572) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107194376) (lf 79167790186512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 927853678659469352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 1004392886789505044) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 7969795161945964691476) (lf 3309861) (lf 3309861))) (node (node (lf 4362346513) (lf 100059182333976) (lf 4362346513) (lf 4362346513)) (node (lf 58829174300683) (lf 1117004865827602476) (lf 58829174300683) (lf 58829174300683)) (node (lf 1974385) (lf 13557555274) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 90164651589668) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 1062942977796407338) (lf 4765048839)) (node (lf 32439284424723) (lf 837755296490520604) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 7527136375461634375738) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 8707691939896383438856) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 15838576710) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 112155286667304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 9150666037728258162766) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 101162049536012) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 963849490866176016) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 1117024657037197352) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 122606552842276) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 1098959680723976212) (lf 3506479) (lf 3506479))) (node (node (lf 88255274414891845003001860) (lf 360472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 918833285130780718) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 15838576735) (lf 16577880275) (lf 16577880275)) (node (lf 3244397) (lf 909817291662245924) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79174032212100) (lf 119857706909736) (lf 972875383026942002) (lf 79174032212100)) (node (lf 31339638579221) (lf 85767544487964) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603545) (lf 9150485886046581620800) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926889558125) (lf 1062924286098456584) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83418980840614172431630340) (lf 1080973874818842696) (lf 14764802140) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 927840484519739432) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 138555109113976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 851980) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 100065222246416) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 981883680853491756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129722466349) (lf 14966669354) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 747687702123823140) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981061849222) (lf 981883680853491736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129757137707210) (lf 7084369478396991160372) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104664576181) (lf 74770817318920) (lf 139104664576181) (lf 139104664576181)) (node (lf 3408249) (lf 7969822193439333613606) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 97867943788586) (lf 548875)) (node (lf 128654337392778) (lf 12885426200) (lf 128654337392778) (lf 128654337392778)) (node (lf 7583932433) (lf 12080283700) (lf 7583932433) (lf 7583932433)) (node (lf 16577781975) (lf 738665109706276872) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 138549404860460) (lf 8707773031077955321912) (lf 42334217707533)) (node (lf 101716973740181) (lf 864776895999770652) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439179) (lf 117661166649416) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204256988) (lf 11006148620) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 13745439023113) (lf 1135024766928781398) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 963875879145439272) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 122607492284428) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 6272640663966070390804) (lf 3391773) (lf 3391773))) (node (node (lf 1237135) (lf 85764591550488) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 918844280247222316) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 778300) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 7969795170742057713700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 117658683621400) (lf 11409080362) (lf 1089541)) (node (lf 11142328850567594852390) (lf 688152) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 8855355989767643299894) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 765686707470549000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 864791194952532022) (lf 129749620408380) (lf 13892706443)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 131955086458956) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 93463186325516) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 1116971880478343184) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1117004865827602472) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 9932627988) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 828743699994705940) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 112155286634520) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 117653516222508) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 14093639762) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3514795) (lf 990882084149493796) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 10939105320) (lf 828760194950823986) (lf 11208351879)) (node (lf 102816619602099) (lf 85767544438812) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 8043681238323460374586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 990866690986704904) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 13556842570) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 131948911886376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 16107044948) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 4698112012) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 1134986279256391696) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 102258474074156) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 1004418176631062564) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 118757188632596) (lf 3309875) (lf 3309875))) (node (node (lf 125355399856260) (lf 98959536537624) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625469003) (lf 918844280247222318) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 16376389748) (lf 16309182643) (lf 16309182643)) (node (lf 3285391) (lf 9002983975657512042532) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960827576454) (lf 131954482479144) (lf 909828284765143096) (lf 109960827576454)) (node (lf 64325524299827) (lf 7527082315773431414812) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426865737) (lf 9298077853035035983936) (lf 66526426865737) (lf 66526426865737)) (node (lf 114852675792889672658419772) (lf 9002983960264349253640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99516339626117) (lf 13691805772) (lf 16375513192) (lf 99516339626117)) (node (lf 66524279119913) (lf 12080021544) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 105015306608690) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 129749620408332) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 7527172381168909221904) (lf 221207) (lf 221207)) (node (lf 12953526433) (lf 864791188308672556) (lf 12953526433) (lf 12953526433)) (node (lf 110016824881924623630434348) (lf 12819251250) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 1135006070465789976) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449731147) (lf 9150404814656219037748) (lf 7449731147) (lf 7449731147)) (node (lf 139104664461493) (lf 990866690986311688) (lf 139104664461493) (lf 139104664461493)) (node (lf 3506553) (lf 11140562982) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 878301992559493136) (lf 7969822195638356869162) (lf 1204357)) (node (lf 24741897609229) (lf 927851479636181016) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716463577138528272) (lf 119858847760436) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528440393833) (lf 8117306057544056471560) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000833945388945089052676) (lf 13086916654) (lf 8707836081472738623544) (lf 81000833945388945089052676)) (node (lf 134702322573461) (lf 900805693018800156) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733373595) (lf 138551887888456) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 990882084149297164) (lf 1007711) (lf 1007711))) (node (node (lf 48932092846101) (lf 16107462768) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 1135012667535654952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 14965768204) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 747678908983590932) (lf 3408159) (lf 3408159))) (node (node (lf 1826959) (lf 864776894657298456) (lf 1826959) (lf 1826959)) (node (lf 5973286921) (lf 13422362668) (lf 5973286921) (lf 5973286921)) (node (lf 7584210991) (lf 122609640030268) (lf 7584210991) (lf 7584210991)) (node (lf 3293521) (lf 101166076067876) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 136352529055768) (lf 120957688315946) (lf 1409392645)) (node (lf 1573008) (lf 16643981336) (lf 1573008) (lf 1573008)) (node (lf 64327403610195) (lf 1116992771199762486) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641107641) (lf 8707628889501600137224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140957193) (lf 981884785264377910) (lf 1062968266563715132) (lf 1140957193)) (node (lf 101717107957927) (lf 9150666010240467468316) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398229021) (lf 9298276018015710412876) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 828760191729549324) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 7600761199080276983824) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 688168) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500509225) (lf 972858889748545556) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 9002839851673342902292) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 138546786926616) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 14362001452) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 14764728412) (lf 1990771) (lf 1990771)) (node (lf 3342691) (lf 11006427172) (lf 3342691) (lf 3342691)))) (node (node (node (lf 22541666230281) (lf 107214597963816) (lf 97863514685490) (lf 22541666230281)) (node (lf 6863008549520194945170) (lf 1134992876326158364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 113262180548666) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315739) (lf 111059801817096) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 13087801408) (lf 120960372670546) (lf 14161436819)) (node (lf 31339772813337) (lf 105557411610664) (lf 31339772813337) (lf 31339772813337)) (node (lf 778331) (lf 131955757547606) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 6979813388) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 918813493921415184) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 376876) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 1099000915631702052) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 134150351650836) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 131948911902744) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755149) (lf 1080976068271767598) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867061) (lf 1099000919121363032) (lf 68727597867061) (lf 68727597867061)) (node (lf 3457393) (lf 9003074047650059616292) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1812045835) (lf 98960543219756) (lf 1062950674377441336) (lf 1812045835)) (node (lf 33538930286629) (lf 98966515908636) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043081) (lf 117660629778496) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792886373586534460) (lf 765693303332175884) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98966046916740) (lf 13825761358) (lf 9002956974950468698186) (lf 98966046916740)) (node (lf 66524816023577) (lf 864791188308672552) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 122604673400840) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 129749620686860) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 9150485859658302554128) (lf 778263) (lf 778263)) (node (lf 614467) (lf 1080963973643681836) (lf 614467) (lf 614467)) (node (lf 132507057873101) (lf 105015708975160) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 9002758795676143108132) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999397) (lf 100061195714584) (lf 57728185999397) (lf 57728185999397)) (node (lf 130856783569098) (lf 864790090139303988) (lf 130856783569098) (lf 130856783569098)) (node (lf 1117027414004498612) (lf 6272559592575707807752) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3375485) (lf 111061815083046) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 91266445000742) (lf 90117)) (node (lf 1400875) (lf 102260219002904) (lf 1400875) (lf 1400875)) (node (lf 7583948877) (lf 8855337974269622157364) (lf 7583948877) (lf 7583948877)) (node (lf 7986667575) (lf 8117233999950018412552) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 109964249595948) (lf 118759604551736) (lf 13624270987)) (node (lf 64325255864341) (lf 7084387479601361141788) (lf 64325255864341) (lf 64325255864341)) (node (lf 136354006221000) (lf 918844280784126024) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224719069) (lf 972858889278226444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838921751) (lf 1335380) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 864793387331960872) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990851) (lf 122604673794056) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 6789140490831622602772) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 113259361976336) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 102260219002924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127590605) (lf 14966784056) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 13086556184) (lf 93463186473002) (lf 1335431)) (node (lf 33538124849165) (lf 1135017065582231576) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 105565330604086) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305946681) (lf 6789149491433807593480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1171471) (lf 963877534721294388) (lf 13556596796) (lf 1171471)) (node (lf 828761849185206420) (lf 112160655638556) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138003407790235) (lf 9298086866831360507980) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 828753594659684364) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 1135039058432458864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004372998078634) (lf 13422362664) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 122609640030220) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 765693307493105684) (lf 3195173) (lf 3195173))) (node (node (lf 4362346525) (lf 1134992876326060056) (lf 4362346525) (lf 4362346525)) (node (lf 1646728) (lf 112155823800364) (lf 1646728) (lf 1646728)) (node (lf 16040943823) (lf 134155384815676) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 8707691955289546227748) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 864780749122306076) (lf 8707773023381373927466) (lf 11074183301)) (node (lf 1466419) (lf 85764994301980) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 138550679928886) (lf 64327672078421) (lf 64327672078421)) (node (lf 1121531563521802424) (lf 828737102924939272) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 14496235590) (lf 3422724115)) (node (lf 135802102669463) (lf 102258474057768) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718491165) (lf 131955220676686) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 909828284765110284) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 900799095143464976) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311925) (lf 16107044904) (lf 68723839311925) (lf 68723839311925)) (node (lf 108807751488355205353373736) (lf 860288694903832612) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408175) (lf 972858889278554132) (lf 3408175) (lf 3408175))) (node (node (lf 29140078370853) (lf 109955994976280) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 16912449580) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 1826920) (lf 16846332147) (lf 16846332147)) (node (lf 3342697) (lf 129753378816036) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605869319544422404) (lf 109964249595944) (lf 11946229810) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 85767544471580) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9298276008120105762874) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 129751499767816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801187861) (lf 981894683016511560) (lf 14496366680) (lf 46732801187861)) (node (lf 31339772715033) (lf 864790088797028392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 138553095848026) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 14093533196) (lf 3285391) (lf 3285391))) (node (node (lf 120957017759898) (lf 7527082309176361648144) (lf 120957017759898) (lf 120957017759898)) (node (lf 1564855) (lf 927840484519739436) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 105014769451050) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 6272640672762163413028) (lf 3391803) (lf 3391803))) (node (node (lf 126456052375714) (lf 918833285130780696) (lf 126456052375714) (lf 126456052375714)) (node (lf 14765629642) (lf 136347495596078) (lf 14765629642) (lf 14765629642)) (node (lf 112434676543674628493180980) (lf 747672307484426248) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3309941) (lf 801731997163995174) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 90119) (lf 3441023) (lf 1062940778773151782) (lf 90119)) (node (lf 90068884532266470469812234) (lf 900825483422728216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583948817) (lf 9298077846437966217268) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 6272631650169745866760) (lf 16712130743) (lf 16712130743))) (node (node (lf 909820593553129611) (lf 1597484) (lf 134152767569976) (lf 909820593553129611)) (node (lf 64324987297813) (lf 9297996768450533867548) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 8855365006862502707272) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 765702099425329164) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261814) (lf 1135009369000722472) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315726437) (lf 1004421473286946824) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 738671709728833556) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 131951059927056) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 963875879145439276) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416012) (lf 1062972119954849848) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162443) (lf 6789203550022498926628) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 109964249595928) (lf 93465468174378) (lf 1335443)) (node (lf 11068532865973856059428) (lf 1117004865827602456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120410953375891) (lf 8855337975369133785142) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 747672311913824264) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956875) (lf 1135006073083625524) (lf 852028) (lf 9731956875)) (node (lf 1098977826827436180) (lf 1116978477548601372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029609626) (lf 1135019264605585484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 828755793682972684) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 810727101253746704) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 112155823800360) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781927) (lf 828743701672427540) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 801722104512135188) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 102258474024984) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 1135019264605519916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926084186217) (lf 13556768842) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391835) (lf 909817289648865316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 1080953531236483100) (lf 1098971775352242218) (lf 9597689991)) (node (lf 63225878470707) (lf 864776894657396764) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544200349672429731860) (lf 864793388674187322) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8389615707) (lf 9002839845076273135624) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 981891933633462330) (lf 16375513158) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 113254932512808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053652125) (lf 14362001492) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 1062950674377408524) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 981863889644093456) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 1135043453861691432) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 12819136548) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 9932685332) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 131948911886360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241755211) (lf 98961684070446) (lf 6241755211) (lf 6241755211)) (node (lf 16577880243) (lf 15839518828) (lf 16577880243) (lf 16577880243)) (node (lf 3260781) (lf 945846088681275428) (lf 3260781) (lf 3260781)))) (node (node (node (lf 900799099506311300) (lf 1335336) (lf 1098976173398753330) (lf 900799099506311300)) (node (lf 64325255864371) (lf 1116978477548290076) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882121) (lf 9298059838636526469184) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366077) (lf 8117540244724680163336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980840616371454885892) (lf 112163272949836) (lf 129757136912476) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 98961684070440) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 9298276037806919712880) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 15838576652) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 7379535378184181071888) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 12080021548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792233005) (lf 1062972119015325738) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178813) (lf 91270471270436) (lf 3178813) (lf 3178813))) (node (node (lf 31338833174565) (lf 12080021528) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839494349) (lf 7527091336166825705524) (lf 15839494349) (lf 15839494349)) (node (lf 139104933028069) (lf 9126903816) (lf 139104933028069) (lf 139104933028069)) (node (lf 3424633) (lf 828753597881057318) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047581200) (lf 828755793951522858) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 1116998268757737496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583899665) (lf 1080962874132299828) (lf 7583899665) (lf 7583899665)) (node (lf 16577781943) (lf 90169080578056) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740957888517) (lf 107214597963822) (lf 945857083797553208) (lf 24740957888517)) (node (lf 134702591025331) (lf 105563585773596) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139091) (lf 119860189937736) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 90164651393036) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 14631067738) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487963) (lf 981890277923356712) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 105015708942348) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 6789149498030877360148) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 85764859985944) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 927851479636181036) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211051) (lf 1826876) (lf 7584211051) (lf 7584211051)) (node (lf 3178833) (lf 801730900605157412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 117660831105048) (lf 111062083518506) (lf 872488965)) (node (lf 11142328850567594852366) (lf 14362001432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 9150503894947532996662) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775325369) (lf 93467615510536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706439) (lf 900827140072210486) (lf 1062960569982206012) (lf 13892706439)) (node (lf 65424633258023) (lf 131951865233436) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 136353133035596) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 972870983906312204) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 1134986279256260624) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 1135019264605519912) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642313) (lf 12819005460) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375401) (lf 8117396136133673811988) (lf 3375401) (lf 3375401))) (node (node (lf 319523) (lf 5637472280) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 688172) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194349) (lf 14966997074) (lf 16175194349) (lf 16175194349)) (node (lf 3162467) (lf 90166933291044) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 13086588968) (lf 9002839868166017318962) (lf 11208417415)) (node (lf 100617462112403) (lf 963856087935942684) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 109963645616186) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 74773770502152) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 129755928952906) (lf 14161207443)) (node (lf 1515577) (lf 136347495268392) (lf 1515577) (lf 1515577)) (node (lf 1135028616763637916) (lf 16643981396) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018097) (lf 111055640952844) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 810727101253910544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 95509714816837451367415836) (lf 105557411610668) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846266603) (lf 1004421475165995044) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 120956211920916) (lf 3326259) (lf 3326259))) (node (node (lf 1026919682161262724) (lf 102258474074136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458688525) (lf 13422362670) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224480056519836713138) (lf 122610042732614) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375473) (lf 990882084955062308) (lf 3375473) (lf 3375473)))) (node (node (node (lf 109960827576452) (lf 136352529055784) (lf 972878680487854136) (lf 109960827576452)) (node (lf 29140480991253) (lf 810733700471226396) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 113262583201856) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672658288700) (lf 990866691792273416) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733704834072708) (lf 1135019269370642508) (lf 134156257230956) (lf 810733704834072708)) (node (lf 66524279119897) (lf 1080962874132037672) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 12818571324) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 990910671452045324) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 7600959357463881646096) (lf 221199) (lf 221199)) (node (lf 17248559289) (lf 900819985864507436) (lf 17248559289) (lf 17248559289)) (node (lf 110016824868412175078228012) (lf 14966734898) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375425) (lf 8117315080136474017828) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999399) (lf 864791188308672536) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302181903) (lf 837768492375031860) (lf 5302181903) (lf 5302181903)) (node (lf 1135043461982863588) (lf 74773770108936) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539321) (lf 972868784883204134) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 828755796904312874) (lf 1335429)) (node (lf 59926403964965) (lf 109956800512024) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271052682723344) (lf 131953475846196) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 66528440295481) (lf 738665112659066888) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 81000834017446539126980612) (lf 1335342) (lf 9002983986652628320312) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 109961632350236) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139035) (lf 9298276015816687157320) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 90166933094412) (lf 974943) (lf 974943))) (node (node (lf 48930482233353) (lf 16107724912) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 918844280247222312) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 516108) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 6789167512429386874900) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627507527822) (lf 900805692213133336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028745) (lf 1080973869248479276) (lf 7047028745) (lf 7047028745)) (node (lf 7449731119) (lf 122610042732604) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 828752496087728164) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483134469) (lf 89620666974236) (lf 11409358890) (lf 2483134469)) (node (lf 1966272) (lf 16912449560) (lf 1966272) (lf 1966272)) (node (lf 48933972369429) (lf 117659958689846) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956054201) (lf 97865662087176) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731956873) (lf 12215148598) (lf 1098997064119550012) (lf 9731956873)) (node (lf 101717107957911) (lf 9298275991627431346204) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 13825114190) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 11945787404) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 9150287701274697891856) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 136347495596072) (lf 68723570860077) (lf 68723570860077)) (node (lf 108807751488355205487820872) (lf 1004421474092253204) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260715) (lf 9932603412) (lf 3260715) (lf 3260715))) (node (node (lf 1368227) (lf 98959536521240) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 1117010363385823276) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 14967079004) (lf 7852679251) (lf 7852679251)) (node (lf 3178857) (lf 111061680865316) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40133852274697) (lf 102265520603176) (lf 1062947375842558002) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 810733698323677212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568621101266) (lf 12482936890) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16846315707) (lf 115457848393736) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 14093713490) (lf 1220629)) (node (lf 66524279136309) (lf 376872) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 136353804124246) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 129749620326412) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 9664036880) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 819754091852234796) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 12819152934) (lf 16040943787) (lf 16040943787)) (node (lf 3473719) (lf 8117540251321749930004) (lf 3473719) (lf 3473719))) (node (node (lf 30239724199943) (lf 819754091852234776) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315496973) (lf 1117004865827602478) (lf 7315496973) (lf 7315496973)) (node (lf 66528305913909) (lf 1062970465587028060) (lf 66528305913909) (lf 66528305913909)) (node (lf 3482023) (lf 6789167522324991524902) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885787659) (lf 100066497314860) (lf 1098979471933276216) (lf 2885787659)) (node (lf 33538930286613) (lf 9297969746852769595420) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006221000) (lf 119859653066816) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245805) (lf 801722100888010764) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 98966516703364) (lf 13826023502) (lf 990910672257384536) (lf 98966516703364)) (node (lf 66524279021593) (lf 900819985864507432) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 860277697908342792) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 134148204068876) (lf 3244301) (lf 3244301))) (node (node (lf 516111) (lf 9298059812248247402512) (lf 516111) (lf 516111)) (node (lf 680003) (lf 1116992771199516716) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 122607895019576) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 6789167521225479897124) (lf 3522881) (lf 3522881))) (node (node (lf 57727112224777) (lf 12214255640) (lf 57727112224777) (lf 57727112224777)) (node (lf 122059683872910) (lf 105565196386356) (lf 122059683872910) (lf 122059683872910)) (node (lf 1135041812513980596) (lf 6789068426640514777096) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3391869) (lf 115459861659686) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8707773021182350671910) (lf 155653)) (node (lf 32438747504683) (lf 12482723864) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302231057) (lf 9298059832039456702516) (lf 5302231057) (lf 5302231057)) (node (lf 16712130803) (lf 666607518621007880) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 13086916652) (lf 120958627840056) (lf 11476885643)) (node (lf 33538661720085) (lf 7379535384781250838556) (lf 33538661720085) (lf 33538661720085)) (node (lf 16644776136) (lf 112163608428616) (lf 16644776136) (lf 16644776136)) (node (lf 141304224653533) (lf 81370839941132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 1597524) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897460) (lf 900822184887795752) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 12818907144) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 738671706776043540) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 9664364560) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 12482723884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 972882535221231672) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260743) (lf 8117333094534983532580) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 10939105304) (lf 909820588183748650) (lf 1597575)) (node (lf 59927477723173) (lf 112155823800344) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 9150449851752004452406) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66527500640313) (lf 747672308961034248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 12080930868) (lf 14093533244) (lf 3154255887)) (node (lf 1098979476296319140) (lf 9298077833243826683932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675210) (lf 981896874993287244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 91263491948556) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252196339615170568) (lf 702640708586242064) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078618) (lf 1117002666804314152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 122610042732556) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 8707628896098669903892) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 2953117720) (lf 2214797329) (lf 2214797329)) (node (lf 14497161352) (lf 13690830892) (lf 14497161352) (lf 14497161352)) (node (lf 16040911055) (lf 778310) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 9002839860469435924516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 981891931620196380) (lf 972870984980430890) (lf 2617319431)) (node (lf 32439284441139) (lf 810733698323644444) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 9150666024534118629430) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315055288) (lf 7969822176946659196936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5570207763) (lf 900827140340645946) (lf 14764703814) (lf 5570207763)) (node (lf 100617327796375) (lf 105557411594280) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 136353267253326) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 972878680487821324) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 918813493921382416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 16643981352) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925227) (lf 1004403882979688484) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 990873288056471572) (lf 3440943) (lf 3440943))) (node (node (lf 88253503491431971867082756) (lf 112155286667288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058123378647646346) (lf 1117024657037197356) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 15838576703) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 134151425392676) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110510650499207) (lf 113262784528424) (lf 129754318340146) (lf 110510650499207)) (node (lf 33538930286643) (lf 10469343260) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106603593) (lf 7527172407557188288576) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072701) (lf 134149546344456) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 13423108168) (lf 129756868477016) (lf 83417800140907063963435012)) (node (lf 66524279136297) (lf 900818886352863272) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 136355548954736) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 14496235532) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408724) (lf 810727103401459728) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581121) (lf 98961684070444) (lf 1581121) (lf 1581121)) (node (lf 68727060930637) (lf 122606955495466) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 6567788577942053109796) (lf 3440955) (lf 3440955))) (node (node (lf 126455045701766) (lf 98961684070424) (lf 126455045701766) (lf 126455045701766)) (node (lf 15839371466) (lf 14630469678) (lf 15839371466) (lf 15839371466)) (node (lf 139104933028083) (lf 765686706262343688) (lf 139104933028083) (lf 139104933028083)) (node (lf 3252619) (lf 828753594928267302) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3473791) (lf 1098969576328986662) (lf 155655)) (node (lf 102266058326154) (lf 918839882200645656) (lf 102266058326154) (lf 102266058326154)) (node (lf 7583932489) (lf 113261777895476) (lf 7583932489) (lf 7583932489)) (node (lf 16577880279) (lf 6567779555349635563528) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 131952334995500) (lf 972878680487936056) (lf 24740957921293)) (node (lf 93091568025198314593222676) (lf 7379562406379015110684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 963880277192114248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 828752495148040204) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429905047) (lf 14362894422) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261812) (lf 900825483422728232) (lf 136352328261812) (lf 136352328261812)) (node (lf 7852597349) (lf 81370235961356) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 8707601874500905631764) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 136349106503696) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 12885426220) (lf 5973286983) (lf 5973286983)) (node (lf 1135037413930598604) (lf 1099000916973879352) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195211) (lf 801730897652367396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1062942977796046890) (lf 1597587)) (node (lf 11068532865973856059404) (lf 13825064984) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089990970954113218) (lf 9150485880549023481910) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955257345633878072) (lf 8707610875103090622472) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956871) (lf 837769597188259894) (lf 15838576700) (lf 9731956871)) (node (lf 1098979476296204436) (lf 1134992876326518812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956382669815962) (lf 117661435084876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 93462515236876) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 918813493921251344) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 13690830888) (lf 35738222026797) (lf 35738222026797)) (node (lf 135255904018598) (lf 1004403881905946644) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162407) (lf 828743699323617300) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 105557411561496) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 113255335444524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194665) (lf 14966931530) (lf 7584194665) (lf 7584194665)) (node (lf 3490139) (lf 945846087204700196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 828760191998033970) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 900805692213231644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 105565599039546) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9127297032) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 12483584058) (lf 118760812511306) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 5637505064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297944780) (lf 14630469716) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 1098979471933243404) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 9664004112) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 98959536537644) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 11006631972) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 111060607123476) (lf 3162419) (lf 3162419))) (node (node (lf 98967120789636) (lf 136347495268376) (lf 98967120789636) (lf 98967120789636)) (node (lf 7315497035) (lf 900819985864507438) (lf 7315497035) (lf 7315497035)) (node (lf 16846315731) (lf 16376127604) (lf 16846315731) (lf 16846315731)) (node (lf 3309933) (lf 972867686445547556) (lf 3309933) (lf 3309933)))) (node (node (node (lf 900799099506311300) (lf 1597480) (lf 12348522552) (lf 900799099506311300)) (node (lf 33538661834789) (lf 7084360458003596869660) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106505241) (lf 112163071557696) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329235005) (lf 972852293282758664) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83418980840616371656237060) (lf 981896882039767116) (lf 134155183489116) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 963869282075574312) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 105013293342740) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 16375513100) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 7379562399781945344016) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 1135006070465789996) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824881924623630630956) (lf 1004403883919212594) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277117) (lf 747687702794911780) (lf 3277117) (lf 3277117))) (node (node (lf 22542605918217) (lf 1080962874132037656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 819754093865517108) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 74771488407560) (lf 139104933028021) (lf 139104933028021)) (node (lf 3449251) (lf 8707691956389057855526) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 878287698908119056) (lf 101166478721066) (lf 1106053)) (node (lf 1053944578863022218) (lf 1135012667535654936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052682756168) (lf 1135006070466052148) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16577650871) (lf 7453223270889304653832) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 107214866432046) (lf 8117540271112959230008) (lf 42334217805837)) (node (lf 99517816152213) (lf 9298023790048298139676) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 131954818023496) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 909817289648668684) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 14631329882) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 12885426216) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 122607894986764) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 747678906030800916) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 810733698323546136) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 109956800512044) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 14965850172) (lf 7584211047) (lf 7584211047)) (node (lf 3211601) (lf 9002812838871671652388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 1335320) (lf 115460130095146) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 14630469656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 113261912113206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 7969759126551875895304) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 927820697673220230) (lf 107214598209590) (lf 990910671452045372) (lf 927820697673220230)) (node (lf 93696104730989123407855638) (lf 136349911810076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 138552156323916) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 990885382684229644) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 702640709391581200) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 13825065000) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642281) (lf 9932890132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 828743702276407316) (lf 3457321) (lf 3457321))) (node (node (lf 352291) (lf 327704) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 131948912214060) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952557) (lf 14496292952) (lf 17248952557) (lf 17248952557)) (node (lf 3195235) (lf 1062939679261163556) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 13086605352) (lf 11945869362) (lf 1122313)) (node (lf 133602945179827) (lf 10469310492) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 9298059835337991585850) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 1062924286098374664) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 134153975529546) (lf 12013756563)) (node (lf 35737953558581) (lf 138546786959400) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297830044) (lf 16912449620) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249018049) (lf 118753161871372) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 837748699420786704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714830349899516968988) (lf 109955994992684) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15906726091) (lf 105014367158308) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 9932963860) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682161262724) (lf 109955994992664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710733) (lf 1080973869248479278) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 1062972121699680338) (lf 2007157) (lf 2007157)) (node (lf 3408241) (lf 1062939679261524004) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 138549404860456) (lf 990893079265771576) (lf 1138699)) (node (lf 64324987412517) (lf 7896017197248293535772) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426865689) (lf 12885590080) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672121417788) (lf 1062924286098735112) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 113262784577614) (lf 1098993765584617542) (lf 85771907383428)) (node (lf 35737953443865) (lf 1135006070465789992) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1564767) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 118754235842572) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 900799095949033488) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 918834384642424876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 110016824881924623227781164) (lf 1004418177570586674) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3408193) (lf 747687705076613156) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 900819985864507416) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556295) (lf 7379562419573154644020) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298276040563618513076) (lf 1062924286097981448) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3187075) (lf 91266444918822) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 107212048072720) (lf 8707691958588081111082) (lf 1597573)) (node (lf 33538124898317) (lf 13422362648) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271052548505616) (lf 136351522422836) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 70926621122665) (lf 8707601867903835865096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000834017453136398098442) (lf 1597486) (lf 1062950674377801784) (lf 81000834017453136398098442)) (node (lf 134702591025317) (lf 8855337961075482624028) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855819) (lf 8043708269816829296716) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 1062939679260966924) (lf 909407) (lf 909407))) (node (node (lf 48932092846089) (lf 16644595832) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109995) (lf 927851479636181032) (lf 138001260109995) (lf 138001260109995)) (node (lf 134156258156708) (lf 1564684) (lf 134156258156708) (lf 134156258156708)) (node (lf 3490079) (lf 765693304540315668) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 918820090991050776) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 1117002666804314156) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194347) (lf 120952655151164) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 7453313358275015016484) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483200005) (lf 89620667007004) (lf 129753781469226) (lf 2483200005)) (node (lf 1966224) (lf 1117024657037197336) (lf 1966224) (lf 1966224)) (node (lf 64327672045651) (lf 119858981978166) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284696) (lf 9002812823478508863496) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805715081) (lf 13087719478) (lf 129749620686908) (lf 10805715081)) (node (lf 135802102669491) (lf 3087368232) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556749) (lf 1117005965339295822) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 101159096745996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 79167790317584) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 138546787287080) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807456308923179341512744) (lf 990873288258060308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 81368558567444) (lf 3391789) (lf 3391789))) (node (node (lf 1400995) (lf 100059182366744) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 14630469676) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 852031) (lf 7852679219) (lf 7852679219)) (node (lf 3211625) (lf 115459727441956) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40134926016521) (lf 107214866432040) (lf 1098976173398392882) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 819740897712635932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917878962176150) (lf 117660227125306) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16846250203) (lf 118756383326216) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 1135012670153392192) (lf 129756465823826) (lf 29139004497941)) (node (lf 35737953558569) (lf 136347495284776) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 138552827412566) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 134148203708428) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575444) (lf 1116971880478507024) (lf 87971467575444) (lf 87971467575444)) (node (lf 516143) (lf 864790088797028396) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 14966636582) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 972858890352525332) (lf 3506487) (lf 3506487))) (node (node (lf 56628540203047) (lf 837768490630152216) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 13825065006) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329169461) (lf 1099008066416705644) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178869) (lf 765703200144965670) (lf 3178869) (lf 3178869)))) (node (node (node (lf 5033271307) (lf 102265520603180) (lf 12348604472) (lf 5033271307)) (node (lf 64325524332597) (lf 6863008536317934354460) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564376776) (lf 131954281152576) (lf 14564376776) (lf 14564376776)) (node (lf 139105067245789) (lf 828743699054886924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237015) (lf 1080977167783411747) (lf 1062968266563846232) (lf 1237015)) (node (lf 106115288719541) (lf 918834384642424872) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 1004392885984198664) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 1099008059235991564) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 7600977371862391160848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1135007169977434156) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 12348547128) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 765702100633337892) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 1080963973643681816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998050958) (lf 9150449850652492824628) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982748852) (lf 666607515668217864) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3416479) (lf 11140923430) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 972868785957175334) (lf 286725)) (node (lf 32438613270539) (lf 1080966172666970136) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583948873) (lf 918833285667848244) (lf 7583948873) (lf 7583948873)) (node (lf 16712130791) (lf 8707529810309797806088) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624369291) (lf 117658683621420) (lf 12348883000) (lf 13624369291)) (node (lf 64325524299813) (lf 102265050841116) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 9150503904843137646664) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 1062930883167813644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642899) (lf 138551552344148) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 918836583665713192) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8929278100447367282850) (lf 9127583752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 90169885884436) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 900825483422728236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 1004421476508172344) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 765702103586127908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 13086588952) (lf 972870983906459690) (lf 1204363)) (node (lf 59926403915789) (lf 13690830872) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 7527172402059630149686) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950943288) (lf 7969741112153366380552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 13087703092) (lf 14496235580) (lf 5301739535)) (node (lf 1098979476296319124) (lf 113260167282716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191345281055680184474) (lf 13690896460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 11140382732) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252200188107210760) (lf 79167521751056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004372998013082) (lf 1135017065582231592) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 134155384815628) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 97866467393556) (lf 3260709) (lf 3260709))) (node (node (lf 4362346521) (lf 98959536488472) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 1080976068271767596) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080995317913796814) (lf 1826886) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3424599) (lf 11006345252) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 8707836073776157229098) (lf 4764803079)) (node (lf 30240126951443) (lf 819740897712603164) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610133) (lf 7379562422871689527354) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410180837560) (lf 828737105206640648) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5570453523) (lf 918841538850160698) (lf 852038) (lf 5570453523)) (node (lf 135801968320663) (lf 109955994976296) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733389981) (lf 138552290541646) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 990893079265738764) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 79170474672144) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 16912449576) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449976939) (lf 105014366797860) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 81370840268820) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 5637505048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1135039055815114796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 15839256684) (lf 16443662515) (lf 16443662515)) (node (lf 3195245) (lf 1062939679261245476) (lf 3195245) (lf 3195245)))) (node (node (node (lf 110510650499205) (lf 117660831105064) (lf 134152364916786) (lf 110510650499205)) (node (lf 31339638579237) (lf 1116978477548273692) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882133) (lf 109964048269376) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727732084797) (lf 74773770584072) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 83418980840616371656237074) (lf 13423370312) (lf 134154915053656) (lf 83418980840616371656237074)) (node (lf 66524279136281) (lf 918833285130780712) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 138554572243056) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 14764703756) (lf 3318163) (lf 3318163))) (node (node (lf 120957017759892) (lf 98965710602256) (lf 120957017759892) (lf 120957017759892)) (node (lf 11806208975238779568160) (lf 963869282075574316) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930605) (lf 12819185706) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 6789149506826970382372) (lf 3473723) (lf 3473723))) (node (node (lf 1035927981061849222) (lf 963869282075574296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129757137707210) (lf 1117024657037197358) (lf 129757137707210) (lf 129757137707210)) (node (lf 136905641320629) (lf 828737101985054728) (lf 136905641320629) (lf 136905641320629)) (node (lf 3375481) (lf 101166210285606) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 6789203553321033809962) (lf 155659)) (node (lf 128655344099490) (lf 105558753935384) (lf 128655344099490) (lf 128655344099490)) (node (lf 5167980561) (lf 963869282075836468) (lf 5167980561) (lf 5167980561)) (node (lf 16577880247) (lf 6789140484234552836104) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 136350381572140) (lf 101162049650744) (lf 42333143965709)) (node (lf 101716973740197) (lf 7527136358968959959068) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357895706) (lf 13422461000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054703836) (lf 90163980304396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963870385950048390) (lf 1080981571400237142) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 918839882200645672) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 122605478772748) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9002749779680795328532) (lf 3375389) (lf 3375389))) (node (node (lf 1826971) (lf 138548129792016) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 1116998268757737516) (lf 7047028807) (lf 7047028807)) (node (lf 1135039063399366860) (lf 1564732) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3244363) (lf 97867541135396) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 13086916632) (lf 1098971775351881770) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 1080977167783411736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 981902380672499858) (lf 112162400469046) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554777) (lf 6789167505832317108232) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 878304194132918326) (lf 16375513148) (lf 13892722831)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 119860458373196) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 11408850956) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 9663873040) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1080976068271767592) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500754985) (lf 122605479100436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 101165002326036) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 109955994943512) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 13825065004) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8657969261) (lf 14094426194) (lf 8657969261) (lf 8657969261)) (node (lf 3318163) (lf 972867685371576356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 101167015591986) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 918820090991149084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 9298023806540972556346) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 972852292208787464) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 13087752250) (lf 120959835799626) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 360488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510666272924) (lf 1135026961187029076) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 491532) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 1116971880478474256) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 100059182383148) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 14966620196) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 115458653700116) (lf 3227955) (lf 3227955))) (node (node (lf 125356406513826) (lf 138546786959384) (lf 125356406513826) (lf 125356406513826)) (node (lf 5167996941) (lf 1116992771199516718) (lf 5167996941) (lf 5167996941)) (node (lf 16846315699) (lf 16375513183) (lf 16846315699) (lf 16846315699)) (node (lf 3342701) (lf 8707836070477622345764) (lf 3342701) (lf 3342701)))) (node (node (node (lf 109960357789828) (lf 131952334995496) (lf 101159767867448) (lf 109960357789828)) (node (lf 33538661834773) (lf 7379508363183486566428) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882073) (lf 9150503900445091135552) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419804) (lf 8707836055084459556872) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339626131) (lf 13691543628) (lf 15838576744) (lf 99516339626131)) (node (lf 31339638497305) (lf 981883680853491752) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 105014769737770) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6979895308) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 105562780467216) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 837769590141796396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016382146554406048989228) (lf 122607492366386) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309885) (lf 7453232293481722200100) (lf 3309885) (lf 3309885))) (node (node (lf 57727112241189) (lf 1116991671687872536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 100067638165556) (lf 5302214727) (lf 5302214727)) (node (lf 136905641205941) (lf 972852292208394248) (lf 136905641205941) (lf 136905641205941)) (node (lf 3473785) (lf 9002839861568947552294) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 107212047712272) (lf 828755794622611498) (lf 1138821)) (node (lf 33538124898341) (lf 918844280247222296) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513252360850833424) (lf 117659824472116) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2039929) (lf 7969732104954111623176) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 109964249595950) (lf 972878681561825336) (lf 80999653353768227677749252)) (node (lf 134702322573477) (lf 7527172387765978988572) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139083) (lf 136352864600136) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 972867685371379724) (lf 1056863) (lf 1056863))) (node (node (lf 48929945329673) (lf 1135026965952036954) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 1116998268757737512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 12818284556) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 91269397528596) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 837755296490422296) (lf 1564815) (lf 1564815)) (node (lf 7047159881) (lf 963880277192015916) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 122609103093820) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 828752495416639524) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 1597464) (lf 118758665027626) (lf 2483101701)) (node (lf 16174817425) (lf 16107044888) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076883) (lf 12214501430) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283577) (lf 765686710423339016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 963877534855512118) (lf 118754235842620) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 9150666036628746534988) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 93465468026892) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 7379400270195359711248) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 119852807913512) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129453998121) (lf 14966489108) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162411) (lf 8707691946493453205524) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 136347495235608) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 136347495596076) (lf 120410282221707) (lf 120410282221707)) (node (lf 140753663541484) (lf 14967046232) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309923) (lf 1098968476816998436) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13745036271621) (lf 100066497314856) (lf 972875381952970802) (lf 13745036271621)) (node (lf 133603213615283) (lf 1116978477548240924) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 9298077849736501100602) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 9127378952) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 107215269298240) (lf 118761349382226) (lf 14161240211)) (node (lf 31339772813353) (lf 102258474074152) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 119861129461846) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 120952453562380) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 900799095143497744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 112155286683692) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 1062972118612672548) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 129752305074196) (lf 3359031) (lf 3359031))) (node (node (lf 1368103) (lf 376856) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 13690830894) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 1062972122102333528) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441009) (lf 1098968476817358884) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1006739467) (lf 98966985670700) (lf 101162049568824) (lf 1006739467)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426767385) (lf 1135012667535818816) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852565098911132447113276) (lf 738671705165299724) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966516703378) (lf 981897981551394894) (lf 129749620686918) (lf 98966516703378)) (node (lf 66524816023593) (lf 837769590141796392) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 120959097626716) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1062968266563715084) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 109960827043856) (lf 188431) (lf 188431)) (node (lf 581699) (lf 12214255660) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 1062972119552196658) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 8707610890496253411364) (lf 3440961) (lf 3440961))) (node (node (lf 31338833158153) (lf 918834384642424856) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 7527136372163099492404) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863540) (lf 6051198663690790535176) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3219847) (lf 1062940778772791334) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 9002839863767970807850) (lf 1138823)) (node (lf 59927477723179) (lf 1080973869248479256) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 9002749773083725561864) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 81000834017453136196747268) (lf 837768497676632116) (lf 1098979471933636664) (lf 81000834017453136196747268)) (node (lf 134702591025301) (lf 9150485866255372320796) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 113263388508236) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 1098968476816801804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 16912769148) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 109956800512040) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 778252) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 93468420816916) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 10469212184) (lf 2214830105) (lf 2214830105)) (node (lf 1769673) (lf 1135017065582231596) (lf 1769673) (lf 1769673)) (node (lf 16175194343) (lf 129749620613180) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 7969822192339821985828) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 134151828045866) (lf 10000343173)) (node (lf 16107700368) (lf 1135043453861691416) (lf 16107700368) (lf 16107700368)) (node (lf 51132995624981) (lf 131953610063926) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 828737102253850632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87970662170760) (lf 1080963977066709046) (lf 134148204068924) (lf 87970662170760)) (node (lf 101717107859607) (lf 98959536521256) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995575837) (lf 117661569302606) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 12348489740) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 819734300642836496) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 14362001448) (lf 35738221977645) (lf 35738221977645)) (node (lf 108807751456828358694338600) (lf 1062930883168428052) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 909808493555843092) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 102258474057752) (lf 1466531) (lf 1466531)) (node (lf 8634058124478226456770) (lf 16107044908) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 1564776) (lf 7718199347) (lf 7718199347)) (node (lf 3228009) (lf 120957285662756) (lf 3228009) (lf 3228009)))) (node (node (node (lf 40134926082057) (lf 105564055535656) (lf 111062620389426) (lf 40134926082057)) (node (lf 8929061900174174208146) (lf 900805692213264412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568621101206) (lf 119859250413626) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16846250171) (lf 120955406614536) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 927851487487967304) (lf 134154512400466) (lf 46731190542357)) (node (lf 35737953558553) (lf 819754091852234792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 131956025983066) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 573452) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 900799095143514128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581247) (lf 900818886352863276) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 91266445205542) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 8707836061681529323540) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 864790088797028376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629963) (lf 119852807913518) (lf 130306960629963) (lf 130306960629963)) (node (lf 112434676557187077582389300) (lf 666607512983797768) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3228021) (lf 765703203097755686) (lf 3228021) (lf 3228021)))) (node (node (node (lf 5033517067) (lf 105564055535660) (lf 111063023042616) (lf 5033517067)) (node (lf 31339638464533) (lf 819740899725983772) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644776150) (lf 138551351017536) (lf 16644776150) (lf 16644776150)) (node (lf 139105067180253) (lf 81367887151116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 1135020368882270286) (lf 1098997064119681112) (lf 3691192343)) (node (lf 136901614297269) (lf 12214255656) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 1004393985495842824) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 112159850332176) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 900822184887795756) (lf 1728707) (lf 1728707)) (node (lf 132507057823949) (lf 12819300408) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 93469494558756) (lf 3162439) (lf 3162439))) (node (node (lf 10920724715757726105608) (lf 1116992771199516696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 130856783569038) (lf 900818887158333492) (lf 130856783569038) (lf 130856783569038)) (node (lf 8121147479) (lf 81372987424776) (lf 8121147479) (lf 8121147479)) (node (lf 3441021) (lf 129753513033766) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p28159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd84191432186c20c820f1c1bb03c507a60dd81e884b306fc12c425d837e097221ac37f086910be1bf842e83c306ec0f0446189c2118222fc4e108bd0b261b182c8859b0d8c1664261837e098212dc1bf04b5097e0df825e842b06f410a43c386fa0f0a1e2c37d078910ce1bf843288b7138422d445d89c211721bac35f06e912b626f84ac8953137c25444a789be129a255c4df09553e561be8f94a32b0dfc8ca4213837a084a8aac51b22a944ee0df913aa22f0d8c88b470b8fda1c2a24ac49503351c6638c817c8eb31fb43ac51c9826e05720e9c1e103c6005427581d29ff73fec80051c7810208428e2c7410e65470e38387e2a38301440f251bf8a5618fa8dec5770afa141a8ddc14101ed46e60df86570ca209828dbc01d09e207428d9c4f9004a079286bd0d70872111c7a750d7a1ae11047a849f5a36627d44d782df15f527d617a89f4a36b1954264868aa367282c60f82e3161910c61bf84309ff73fec2208f16a363110486c47a58882436a387c12d09b646bc21087a90f56201c3fe870f0f4a05540b584508e2b1df438a51af8262193c210848ca35b195c19151ab9f7a3c1c21f8fbe9ca311d42338a329c07167c2ce85068fd71fb43f5486190c2380c4d682e11351380e17c82e715f1218617d82e505ee27ca414c82910460be4430482985f60bdc4144df19ca237c40a781511bbd37c6701814b1be139466fe8de9029a39428d4c04f234f00fc03451a39eb2439c21d90de886317442184c25984a468a504c4e10c22117a218c0d9086125e65928a2100b225e246dca1314120cb44e648738d9e44fc8c98506907321cc46d82f510710c961b08324a34b01040278068984b309417a82df1601309658b82e31849468e4ff89b705ba284a8d0c0cf0865467e00e802500d146768c981e6a33700fc07a9199804201a28cbc4e108fd079e02781e6a32b137c270842ca32714ac29486bc849b06dc126519186fe033c218518f8cae0c928c6c54d036a087c891513f8d9e44fa8c5c6d106e946261bf843093eb27d416e8a0aa30f14640e851858a46011c29f80630de71f043d786f2a30700fc0375181859e0424037517fa1960fbc86a517d814a08d28bdc1ab099645da193c361064d45e61b08657064d45de09b816284271584044821297e301ec2a6809717e245d60da807b04152a5e4b88a97011a2e428b9d0e3072a430a8b8c477192145be237846d192d442e885811d022e39f2885cec5022a3a0a1e8cee71dd60f447704bfd87b20f3c8674bf18e6e1bda5f4ce2f1e36045c80c49efa21627bc5fe8be905f22fc25fec2df05ce2ff24f7d10b13de276c17089dea2db1aac3508644a2d70f4c8755169836a01fc10547078f5e1c1a8b3c4f509ee198a8b2c4ed09de198a8b1c59906ba029411951618ff61ff43ea515f8d8a0daa8aac1b905424552894c07b22514576288866b0ae5456e3a68702a2b3451436686bca2af045c22380e88e9b1fd43a64569a2ae159c2b48cb4a2af2e942b28bc2a2ab010c0e95153815e02fa8a8c5070bca16128a7c0d908690ad61ad82b4878304e409a83c0a29b1384085802f0266066a8a5c7730e83201c3a05149830a065c05f47118ffa1c428a3c6012281451632986510a0d07960dd81e4a2871954264868ca2830d6c0ec8599046a05dc15b465f86c2197c89fc59d0d7944f626f83610cc21af289dc5d101b209720b3c5c10a0e181c2fc416582ca05fc0b3512389d2448c2b9513985ea0b8c61051378a1e072289ac52700920e22899c08509f613e427a8215027600ba898c0610ddf1c8c3fb86eea227444c7cf46478cae1af2321c6470d46190a897c7c90e4944b628c83eaa2571e8c4038708a25300cc1ed80b90135449e2a682212229449627491238f8a1fd43d95121836200ec11381ca8f931f943e4511f8b5208f288ec4f309da084288dc66b0bc544662d6853ca22f185408682cca22b16b42b75113844e3b12888c441018a03aa3dec0eb0e4e1c163e887048aeb1c343d887f081f70d6c07f8601056e18ac3ab88070fcd03de32a84a880e703ec00c80f680e301cc00a80708ae30df43de44e78aea139c2b8505d8d2203ca3dec56101120f0a3c5c65f06451a4606580c903351a3e34786a10d211cc60df829920b90ff627183fc8dd71bac39847878f5e1e1a3bfc7f50f151b6e36d877e8f3b001c00282710f391cde3fa87368f3f1e043c646e38dc61e7a36fc6df0f791e7618885bd049d1e0636f8780839b06e414d81cc8f231e3c3f2879c8e9f15cc3c587f50f891ce60dc81cc8dcf1b9c3c841d183720742396c7f50e59163e3a787e50e7107560dc81d48217041c085802e8b17163c276858aa21f0424082802ea21b195409c84a882f705ec0b9864d063219d42fec761100e1fe21b6c35706d917de2fe84ef0bed442e885910d05e60b6c4f9510da216309416c8a12a2170bb416a82eb13fd4426884833f06562e12884cc4d06662e32625c3331895441e84184372101417606685c704b941360c0818902c53e5609a813907893e360c1818b02c5071e0d881c69f173e2c8268f8d1f6e099c82e4f8b9f1609f413282791f29414e35486a1026e0c927c6c26b05023e32826d04d1f17414c13882871f15414e7d2826d20a541367cb904d04ea41ea882c407193d440e20784011305440620684031911) (q (ReplayFast.packedGroup 6 0xc12953c6a906c61adc1af83050c7d4a9602092a38a360752950c363253f013c0f0529d86860d5a94dc3590c9a1ed294cc7570ee54a5e64a8c89081625da901c5cf24054a563268674a5271b6438180e8a52306ac0b1528f82861984254528d815602b40174317825a193418b528b8c260b42944c60302060ada8fbc351040a47da943c53321c51d963ac8764a3b30cf48ec5281a21e00bc12982cc9e6f392408b8f368ad34a042b48bbea50b12ec25a8cd4a5070b9c07f8601056d4a062b48ce70ad632c293fc46f08ea332a8b8c53501f545be8b78a39143a11ac519516fa2de45c466d4e83829e0544741527d8ace19e293dc10d08c149e62ff8628826704cc0ae40d787a21fb486740d381ae034c0cd5277807e03d24c6c98d080a331293ac361026e066a939c0b317e149c609b8326a43b08442d1921ca487040c921526f852a47fa936c10f033549ae131924b1f1549a618c836d24cf1d8c3ba52658aae0842931c98d198a102464b525fa4be2632930c137231d497e6728411196549762e385f8a4831dcc1b751dba482050c8ed8326a4b7062c8e383268ebb040c301817d0eba0ad292cc5170be9495e02281dea4ab05c418c52538c9619d2928c70d0eb9493e55a84c31965493608282c8a497033412c5249821a117a923c6710fc21d0a3afc75f101105ee102817aa48b0dfc1be84a6a487180c15a5241876e0504255523f876248e291ed233024d3d862ee80e31ec148ee09e819aa4731a8435284ab246f062c1fe52358e2a055a8ecc12d0c9a47640ab52338e161c5a918c7150ce51236097848ca45f062c255522d82ca3e340b180bf007e0194907522b815e2fc28f1d1e306dd48a634880f8a44f00fc86b802ea44b00fc911d0d700d14886385921f8eee0dba90ec56107f9461632a9184a43716042db5219807e03e290bc4ed09fa17e290ac51b039d476e108820d0ac2476a909c739039e005c88e415381be054a908c36d02ae1c4c3bc51f5825a47d2907c133026a00ba8fac33d23e9483607f8126a41746d40b091918b8a4642904c13722f1481e38087cea40b183435e52038b961af2900c59b046547fe02181d4a3fb14fc8fdc6df0e4547461a491d0a3f31ab419351f7825a47d63268318a3e7155c8e551f18d8a0db48f7c67523db1f843ba51eb840a0c628f4c6df0df1479e09c9184a3cb1b7c3e3448f8c9e0e9c24751e3a2ae049a8f0d10f059d477e33084aca3bb037c09151db828612aa387c0df0c061c3a388c7110e31476633a87158e2a200a8ebceb3044e411a8eac04f03c9474e0808126a3a31b141b651cf8a32073a8d7c1390955468e0c580bea33b192c2475185876212aa8c0c227224244bc2b951518fa61d043b09151046505ee326867502f61fe43a08232a2fb037c0aa516b8d960db28afc04103a9455e3868778a2a305cc18c5147825e192c210848ca27f166c11a51378c961232894c08101120ff286bc04b009a066a612c17d0f712fc62d083fe90e716842db486180821ce241cc0d90ba2097a414c1bb10e51c3e25a870e9023145c8a8480f86c64602406c3952309202e0dd919c900f0b948a347fd84422fc23fdd0d723451fde01a915681f70b9c07d47f589b246ba3f6c3d522d51f96329913e8fb720a441c420f8376083a3d8c35d22f91ebe4308c2486af0d5c8af47ad844244a23bec1b1226d07160d881c486df0d5c1b7423386ba08ca105c1b504150e0e1bb838287130ddc1c442b786b60ada0efc1b303bd08d61ae8234845f0d7411743ad86f20eb2118c35d046107260d881c8839706c40e5424f836e093a1b5c35706d50da61ab836886cf0d5c1b3442386f6108a1c2c37707090e1e1bb8386884f0dec213448f89b2123a38dc77d0e351dee3be877a8ebf1df43af474b8efa1d2a0bec7b102f91e863d887a08e271ec438947718f621eb2386c7b10e19004e3b880128e571dc439547018ee21c0237ac7710de91d4e3b887528dcb1ebc37247998f5e1e6237fc7af0dfd1f663ed87d88e8f1f6c3a3473f8fb61cfa39ac7db0e691d563f687548f4f1fb43d347e18ffa1fea3d5c7fd0f551d8e3fe87628e7b1ff439e47b5900e1ed2374c8070dd11ea640387a88f47201c3d14761900e1d823abc8070ead1f463e887e08edb1f443b647978fca1e5a3c7c7e50f1d1bee3f286fa8f2b1fdc3ca47b38fea1eca36cc7f50db11e6e3fa879a8d3f203434f480990221a7a402c8090d3d1ee6407869e8f6f202c34f47b5900a1a7a274c7b509d11ece3d984e88e3f1ee4274471d8f6e13a20bec71d02f91c6e38f817c8e2f1c6c0be46e98e2e05f2009c6e900251b9637280128dc31b8400946dd8dba004a36cc6d9002547361f583c4862f0d6418b431986b20c62246c4d90919114626d845088a7136c2295105881a44121d5c37907550ebe1bc83ae884b0dec21251c7837a471a8ddc4df237546b61b091ac81ef137c07b518b86be462a0f3c1bb03cd463e1b0918ea3430dfc8d051698a9e45a21e0c37d0781453e2e8914ea243144c890513586ee44d23c5c3610f154436264910c839b010c0e641cf8372073a106c1bd041908460de8210a39706f410744a589be12921e3c37d078d0efe1be83be87f7138c1fd43f989c60fe21ffc4e307fd0b2e1b182ca859f0d8c16742d186c60b42216c37f08590ca61b083288647) (ReplayFast.packedGroup 6 0x13bc0ea4c9d9a1e001e26f84e3000e32746c58555078e005c6ca8da09bab009c00b80f49b43461c6944d8b9b1634da6cbc4bb1999362e6e18dcb000e4df46c5936b0d5e063c6d985bb0b7e37446b983272715362e9b5850b26fa35a49cb8db3036a08842a6837b26a135960218738993b32746e5800726fa32746b28dc30d721a9c2d685b7177d35ae9be8d689acb089c10c8d6a993b001c64e821904464df46b24c9d89be001c2718555078e009c03a801726ba4e246e18d371b76327437f8729271a098c07c4c9d879200ec04f81511b25236e111828727190a86063824e83630fbc9c04007993a34dc0d882a11b9636b41ea854b00fa001c6e1850b09be236c33285730f9a1bfc04f814707ca133a46dcc9d1a6e06c41508dcb1b86142c0038dad00fa0f5426f84d1028e4b3404f4009807e466407c40079b5a00ec6e583d51a9e152c00480071b86142c9b593971b6645546e885bb224619ac6c942a1836234dc9b58dc30d5e1a9c0c3818f0d6a365c6ea8da10446355c02182a1039a37746c5863f06ea09f43108c1d052a0c948cb88db1bae10e49c24d978452365c1ea81b11b861ae435393a0836334dc0d8820f1a9e49be1118d928363327469b81b11b2b353c107c043230d06c66ca936b1b86137c01d81b10d0e133426883c9028e36b46b98d9300fa09b404f86fb271906c66e88dc30a1e06c46ca8dad1b664e5c6b98379018e16fc13a938d0e421d343d9824f0a8a153c1878d69041e4e8a6cacd9524de353a6cacdc31b2a4e8e56781ef1ab936566ca8acf03f2360c14886af031e0ae4193924a9b2b138c2ab820f24ca007c0f082b904a2360c0fc93a31596365c1f78d94a74707e413c8abea74316dc1f285ad19614e7e0468bae993b327469b539d89c211f26c6cd8d0c42187c6c34d8d9bb218946c64c9d993a36ea9cdc3ef193d4e669198120993b4dac6d68db307a6122464e53978a46369a64ecdad09be138c6d383e307de32729cad36b1b654e4e01f9391809e01ba937c51924dd4e3e2ab8586a71b143c01d81caa717171c066829904bd4e261ef935ca70f1fac3db538599a6138493f5383853a073a9c0c0490a4e0e1a9b4c6a70d6a0b4c9b447178f4e1c5a9bfc4ed04294bce27592f2a6fb137c271937b811215841e353798b8e097a9bbd1ed0ce14d8627084df26c14dd606680f881d303a49b9d1c30bc54dc60c3818f02c548060549200a6df47b4339536d88de305a9b5c4e109be4d929b4c63f232d4d9e2e29194a6cb033c21753638c7211fa9b0c37f229d4d7e0209186a3ff14648ff535d89be138c9adc555077d4d663308143064d4d5e36986448c8f1b3c323515ba2b6093a8d1c17f23454d5618782149c73086471c47bd84461ef29a9c6b30b6d4d468929114a69f1954252534d8aae16229a5c4f703d11ef6142814b0f7a072a9a4c55507854d1e10884f503c94d162b083c4a607142c9819343a3f6071a88ac3db22294d061128edca59b1c043e792cca67f0f6c05c80a0a67b195435e533b802e084299cc48526621b4c35e5337899a135409c84aca6631214304847ca5b31d7c15b52cd8a9616b496c511b80fa152c99851118a460e5402383868fc7148c1ca92cc8e0f0a2488d814b0fc61c1c88851758a9a08848ba53358cae1a22999c52524ad44661cd9118a6630f541d6532f8be21a22996c08701120c9a93dc61524f51d3e03e854b07aa1d3c1d6532b807600dc6f5525d85324972994cd5b264f07bc6df521183464842992c0c70b7e1092991c17d0f714c86343931f8a2e17ea0eecd5b03660d840ee81db0e3e1b642a2807504294c7608b8062a637003c12753198ef61fca98bc24f0ea61c7a98ac74d0ed529f653e81d914912d465a881d915854c4e06780f4a62313b4987c4fd0be54c3636c8702a6170d841b185c7052e096a957c28f255d4c261b08363052a492a983c54d0add446e22085bb223508260ee82090f654c1627784fd0b1908fe1af823ea25f44bc2b752cd808e4b32981c5230b5a0e3c29e530180c21bcc29e52cd87de0e1a6adcd5b2542452496652ff8a4614f23cfc79f07594bf62e29188a5f713f410a52f980f601f46b392db1b514bde3c3871ca5eb0b9c17c8b708543146c15081d4a5e713d42c652f1802a0742977cdbf0a1e352a976c2ad25ce0a92975c5170be613f42c252e989d613d42c452e786c20d8c972c0cd04c14b8e2ba8122a5c3145c34385f28beb13f42fa52df802a008407c430786c60d7c18352b986c20d8c6e692b91ae14b7603d809aa5b70d8410952d9879a15ba96bd1fb0a794b562a687b28f0b1e1465647f78a9e0eb23c2ccb308de289a2f0c5e123861fda2f0c50d04ee1782371c6e30f0947f628791fd0ef905f626e80a902f94b4e3c086dc8bc316f42f052d18dca1ca2967d103191210144bb52cd86be08e2965c61709094b2637f809e8707148c1c145e18c3e111c2f052c78b6e08ea962c0d90ba20982961c5550b094b060e288098df6026a3a5c74b10114afe28d81d0a57b472c10684ed002e074295dc36123e54ae62e3825aa56f01ec04f52b5862215348ba46fb8df61c92959c6870bf50e261ca8523008e0e22211c5bf018e108a958c0cf01f124ae05c892aa55f0d841b1825b04b213bc956c01903a90c1e9538306a55716f42f051a18b8a4682954c36306be))) (q (q (ReplayFast.packedGroup 6 0x1ba23d5c4f709fa169a247c4dd091e193c3d553ed833e4fb41b5544181be069c1a484c106ae4fb63bb87790e161c4c9f6543f81fe1804971543d85d6307298ad31506a5042616682cb02120792a1dc32327874f0c1925439827e0842a1bc59d0d5a0c9419381bf04ae08440148e02a8472f04a118bb2a86b4ed41f2543389fe169aa18c5510b0d50be09b8251064950b60dd81bf05954fb69f68122a8571ab43528688900b1fe433947ab8f5620129d1c5510b112ede2d293a297631b042eb8628972f1aec35c869101e911ae5d8877688cf11ac5cb8b9d08ce2e524e3c9c7173a27342398bb6938f271c23b84751729271e4e18471138d176e07085db25c550a614e8688a4870dfc22d4827904a209c283488b9112222c2834bbb84aa0b325d8c60302061ab435987a70eb2490a235cbb108d611945db4bb1976211c45dd54278a6614e4568412981c214d436384750bb604a29ebd3d71376271c0718992a84b042c22f524388a2490c20f82430ba5508e23a89c8a84304e4219541f866219342eb8672a83b07647fd410788be041c22d4cb99972176c6054715895a062423041558e2a05522eec5dd18391c663b18718a8372e645d78401174950661a48a64a82f1934a03541589961a328d7c4c9235d4b8e971862897af2f5c2028bdca827023c52f541184a2445aa07c10d05a15036360812881f7076407d540b820611429ebd40b27ae296aa05c0dd01be2d92a04c3010c7d501e1ad86030ebe4a22083c10708654ebe0138135275d5016128918ea807062416854018956129409e9188a7ff455c41953fd896231ea9edc3951f714bfe02393db25fd4fee348810ea7f3101c63953f78636066a919d23302454fd606a819a823f455c08f53f3880e2eba2bac575024d4fc609385750c514fbe01d8eeaa7c30434167532f88ee03ea91ad3e117811fc606984328e1b00ec38692dc813b00ec04e870d8df6071a316c12f246a494a0b5c6ad0d4a4cba094c62d0fe21c34092c12902d604929f6c17102a94fae1f48ac8a7d3013423052998d92069c94c53e784224f9600b801f00dd1d56027804d05a10a363bb875505194f8e1758ac4a7c311bc5dc53df8eee1d649445299a5064a641b553dd85ce0bec56044538702114a9edc6f300c14f660698434a7af038453153d58c721212050c6010c550276050800301394f4e148815ca7a304dc19247d78fd61f5a9e7c3db1d214c3698680eaa79b06ac0ae53cb84260f929e4c5bd0186093a9e3cb1906a2292a3dec0c30f794f1600f8210a7870214108475d89b61d7288cc50b22311c1e2888706a67f00cc99f51158a16445293ec6c324f9476e33091da9ec313047b0480ba542202a66dc0d519b54e9672893a4a6bb143c9ae5195807a4652323c3610c8d4f0614f92a882fb0d740be52b5843e4ad2247c131091d451e25a914683a706e40e9430785360c1a999c1f526650c5e19e8316a3a3068c8e85185898a46128f3c4c723cd4efe06d8d94a21b137c88653bd871e3ee29ddc01b003a380a9dcc491078948b60d5922ca52f0ecc05883faa493185492442b58c020ad28b9d1731925104e2099296a76f04e42545173931210246604e5da2e63972209d3b70812104c66153b79306101c4c553b58ab20f1a881d10312fe102464f53b3a766262c206897ea767104c2078cb0a76331cc2048c669f23326466a847314753ca67c88f2904da3c227c8c28504de3e429d7c0f902bd4eb60d580ad0335395e9d58e57071e398272bce5727570e6c1c890c6a753356c0f781eb1b110c1e8aa830699b7063c0c68a6da406097a419c1a7024520c641888330a0d283e26d8cda933326645368bf901ba283a536c0e301be277a4ccc99914da038454853a5947211a466d53a38b46141a9c1c5c70be54dae366863ca477137c91d534b835a0dd268ac43b088e4ea46e84c8d879a0fbc65047bd8b7a0932391d3a91b2a369c3de8db7089e1c8c6d084e1073e323267cc00719f11ef63de8d950e462ce23dec7bd0a361e1c68481fd2706360a3ded34b0f7a001c9668d148f7b1c8c6a7850f007a4d9c6d98d931a4203143de534b83f2353a8cac27f0391453e8a78d41050a35ba8a7c27304de3522391d14f232a4d9c391827f1b66360c21d92cd1b6d1c8e8ca93670e4636cc21d93a31b6d35762018b348e4746549b3914f007a143c6d39397032a138435a8d5d1b6610fc21d8dbb1b6e4b346c181f903921c8c36f93a50c2e11ec9b5838b059a14f42e385ad26954e9639186df0a1e4e5c1c7853ea6d7013c9cb84e108f60e2c29e81e90b5a13dc9a5d2e11b95465627084df1aba37442208db3085e465401084f703c9453e9d293ab1a9e453c27084df1aba37446d98447085e46546db8019004213dc277936b03a9453e0ca84e10d6a137c6ae8db306fe453c2179195059a00849a553aba74a4ea69b38db2a74f146c9c153a5888210ec6a78dd11b6e1e1c9d1c4e1074611f23c3c51b26d91ca63c38728a7431a242685385804e0f1a9b6c04103a14d563a681b70f66093c2a29354a54b0a74952536b83d20bfc23f535d83f607229a8c51b052e457a96ac63f08fd33fe0f781fb19fd4b3631c91969bbb377413382791add37766bd826d1ad934460668d109baf4db44f54da1872636da6cac0071a41362e0da850b25a9343e066829504be) (ReplayFast.packedGroup 6 0x475c7ba4f7397a616cc11b947f1c6e06ec8d994b49c6f0bfc71b4e1990da21aca5a45299c323dcc0fd81ed2011125629481e281b30c2c35992c129fa11fc24a80d8aa070a4c9604afb961a2c941708afaaa0311a459f54ffa74a2ce2a7ec30b24f611fa960c30b281e11fa8ebce0b23ae4b04a554e378d5a1a94359830b0d120a4c1684e219c6e07cc71054fb9be607cc6f154f985ea0b744fd4afd93622c3c16f8afc96632cc458782e115f9392635686a5052e1a22716ce2d1f4653e470e4e2d9c9253e40f58e2c9c9339240f68feca9f307dc0f88f76a9ef3e8c76582192039475e11391d6a9eb39b471381ef1c2d3a7674e821d1f1150a635686a5285149fe35686a524fd521611082291ef94b061108fd2a4ff156ca2492c12871382e7059484a3af07b493f4f83a3ae3e0c1108e969c1708841138e0aa9e70f341ed8ee0a9e3411c77b82191f9d402e2f686889eeb3dd48058fd503da39d27bacf751c3a07bc7164f7583f63dd2a77ce450736425a5e9cbd329b9539671f8fe503ea41da5e9c6b329ca52b45e954838d5a1a94a414bd384760bf45e9548f8c020764a474bd3a9ca0e8c359947f08be45bc72e8a9397a62c8a543ca87152553b6a3290a6a9d7088c56754e587465394a74d4890909539ea2f93a2a9cb08ec18183a309091fde03f87f6a9c73dfc10e8e90a377088c10b8ea09ce73b547d78219204d379610b8de49c5346ec9a44e238d5a1a9434582ab1c46133a70cce291c3207bc73954e1821a11faa6fce9b03da3aa2a6ec23b29b706bc8c554d98d5a1a9434554d7860608eaa61d4c31bc2535610e8e0aa987534c10c94c2a9a7378c0f78df29fa73a6c0fa8e889ee73f4c0fa8f72a83b14a4a0e81af0475524e4d88b3105f22c3a7b7cfc903ea3dba7bacf7703ea3f52789c1f51e2538ae15694930549388e9ac87ec9c370ab415c82aa9c133dd47118e1b1c1207cc7074e239c4607e40f58e2a9c47388c7234f75a9a607f40f881f71ee9534ea698f6703ea3e82a69c1fb03da3faaa68c50f0a2643baa67c6ad0d11533629481e49c4707bc71154cb8a4a53260f791fca98f422c2209080a98b37fc73284411cb507260f681c8a98738dc0f78e20a98353047298e1103de3892a60d4c11f6607d47b454c183da07ec7fa54bf9f7a3c1c2208fc4a97b11c484154bb992211a450e54b9880e2cd2a5bc5ed090952ce2f894b290531aec35686b90d6646cc41454b58d5a1a94344816b296717a470154b1962a29541978b089ccf23bc2068918873339741cb8399071a399aa57cc6505ea285a7f4cfe9212e07d47225101a20232128b8c9b508ee2d125e9ca1d17a630a464b8c9503b21b1c8b854ad8bda4daaa0ec23b03c60bf48c54c83984e320ca0e8bd0a95752ac0fa81fb1ec552ae7c381ed1fbd52a6719839b2075529e72694a1873642aaa42cde50436378293fc21b1d41412610c90489c7337d471c8e1c839301140e451d78436475a669d27f19a544c635286b329093c2678481151f3d072601b9131039151d60df9474a5830a4c34445d18ba20362626c07b04324b02549cc4d152514762f8851ca8c352845468b870672311a672cce528c1528e35686a50d1205aca5154a58d5a1a9434654a38bd22eda626cc4d06722e32a50d4a1068a0cbc5bf54a194be0cb45424c51825e04b4628549f871e41f2816c7670e8e480276dcedb205a08647da44958d761ae4086849524f55276069842ea7f3069c50e5101a202325241ac1a710691fc635d86b90fe131f663393f918f95146287870c88e3514450e8a3108e228e2a4dc6cb06dd49fe93f8a30a933117c8b75495a92a11fa090c1a70241525e61f82df146d525638a84cea927033407a4231840a08c2a48d439292206fc5db549184ae50e2a47c2b70eb608c2a46d45114211f5e3eb85b0a9071a2c14f8164950f520c543832d14c9522e08b8f2ca9131a9435994878bda18faa42c5ed0c81520e1a2832f1709394693f8e5114611c3610c870ca87346b4a1c918ea9033bd41cd8deea8ff06040c880bea8fb14cc2d8547ba1520f2c8514ce5834e068c4cf415582aa19d23f6d3f504c10f466728cc5080e325a06bc3d101ae1fb41ee90d2a4f320e493d51f58092077a2bac1010aea49e28bec4c122f917f62fe91f48eb71d1c3ad4ccf897212fc667448f8962123aa3cc405198551de2a88584a8eb4fd401740d981b210caa29c25128a60c929d8d3b112dd5146a28847708ea323a150c5bd05411c5635686b30e2951ce50e8a2d0802289aa38ca1d080e28b29e9c13727a60c929fac6bb0d7203449fa546f8d960daaa36c4fb0a02169aa35c6c906d5493e9278ce8a82f136ca0b54698b8e0972a19c37d286641c605783fa991b41c4646906ea8cf1b2463e5465a1560e747265463a49245baa2fc4eb28bd50969219424a8c328440cf8a92a8bf13b42d3545d898612ec657543389f250caa2dc559078551662ad8210a8af02140cd545584a2463ca29c189059951466698473192d513e6398c6d0802319aa1bc59d239608440429436a88f0b9ca2353ed85f24fb2a26c2f92899510ea2187088bfb17f494a544d88ea5102a25c37f251e245aa24c55b23954fb61a280df096a4fb2a23c6c1288d176e23a85daa88f067c23a80df0bae50fa8eec19f23b9511612b93d0885310a42e95443825e)) (q (ReplayFast.packedGroup 6 0x41a824c1ab017d402e1b1830b0f5e4ea46a14fef8d9e16da7eac60908bd312e2aa83c6980b43c43d28f548a6714cc5794bf9a6de0db23a5c4dd06ba166c3a582349713145c987858687c30df427f84f10b0e0f825c1c5c508590cae5c48bf916ca0cac5c14bf9867e0cb45f94b899712312c5fc488391062fd41a38c0491070cfc1a68c6a91032204441802e9df313ac27a85869db701b402583fe9d3b3e1c10f8fb28c5b06841a8808d0c593a2e2ae83be9c9314e499742338aa6161a0b6c6ad0d4216da0b4c32d040a1b2c2cc80ed046605b40b9926881db1d0c3a087630ee60c640b4916a81cf1c8c6e1400581da00140734e37a5a20712711c33114912c0e5258b19067a2c0a637cc9918ce0d2454d4b3196623862383c0390e0d30ce3639466985b00dc9ae4c218cb6511255ac655235d20a630a93e08be306dc98b4001905205ac00085f129b62ad49f283eb07ca131460f93b4956b20a40b593e500022ad489885f129b6307ca2d838501f652f260fc5a104752cc65988c21183e31ba610c2dd05ee30ca3e3c7c70839307e1728c2095f72bec61682e505ee307a70cd49f210d30b661682dd18d1334e29a853919292ad60b5800129d11f6e3ed81f903e63dc23edcfcd03d6401a12ad235139105ae2f888290002522403294db0d6653340b587af0fb650b416582551c921474701823a870b53cc1c240fba9262ad407d8c6e956b0bdc17d8a0c82d717c44148067156a05ac0e84b11a1120f6c75f4ab5956a17a42f8851d0002536c11d94371622313654994f6956b17c4a1547c78f2a1f1a2f8c5b30be128ae01d81ef189917c600094dc893f3fbc0f78fa481f70bd45154023803200840374001905200041aa8237004650a493f8ab501f617c42f485ed093e2c445498cd30edd2c462cf859d11152ad6000882906aa08dc35980fb0bda540a3b7ca931db503eea1580238b66000600080fb1052008c55a85f10bd250cc5db4001956a03ec41485ed000250a4a5293e50ede49fc2388b1328361314a1a476f956a03eca5b449f8bda0c2c08683551c6d03ee00094290a3a2ad41cf80fb0b4a50cc2d185e90a0e17b4a48800124fe20a41aa80af162250a4838823b035e1acc23f849f08c206249e6888915263b6c3b7883b0672216a669c76f29fe2c4a55ac6a50002533a07dc0fb073d2a4e70c8a928b5f3f548248ef8870b3bac1e790d281f720a4033806500022c4435d80fb035650ac2f6847f286651b405d93cd026a453207dc0010d5a1a948058001105250a423186ad0d4a0d5493f823b05fa1a2414991ad070a334c70c8acf156a2d644e48bbf16ee16b42d780fa9c3308a410f82251d15334e7c18cd295272a4c747821b1d59334e7678acf1527089ca424385a15a43bc1c2876f156a14d45df476f91ae3a72000ccd310521ab4352876f0b060004a19907107be1a2c2f48bb70047006c011806e8003334c000823b05fa1acca5683d108e22a4c70c853921c538661e88471250e2d0a549c47115251dbe669855110521a949d184ef0be2146411d81af05fa517c9f280bb24ca1dbc8da83c520e11dbe414876f1c451006200910099a700041cf4ab59782318419c8ab4972f4e946694aab9f6629a676c821920551fc685b8ff303de3eba200d105080232c23f6c40d1685000600094d709091dbe01f8b96880344142008cc28ed7049c25cd15706cd0d5602794cc81b312e4666400190521544032806701b206bc18194cd230e02ec00085f10bd21a1c149829f2746520ca1c83e308fe512424f835516723e0c2358a7f14c5127e35d86b908ae1fc424f819a86ab46ac3b5835511ae29fc532476b86aa0e162358ace86ab3cec854843f2149000641480d90176019c8c38065299a50cc181836505fa06bc1c5855105a6199405b86bb0d5a1a9434587ed028e4f4c265847f2892162422684f328be45341f6807504c629a42358355159e1dac3b786db0dfe357404b800100760e147dc4a699f063e9c8108ecf04322b3a3f6c6ad0d4a1a2c4148067230e50cc032855114d20fec1ef858909de1fb45cb82aa8fdb1ab4a3a932d0fd929a635686a50d1620a4033918700ca5334a1985910d66517c3d593a3172e1314155847f0fe251d43f68461027e03f4193820322e22ce47c18a6914ff35740a58e1894d329fc534948f155545c68b8870f297e53ac8ebceed1d0211047715171a15e42942208f3a9ee73a2410e8f6291af088c10b91bb03de3ada235d4e3042e088c75740d99052019435980d90bda5334a8140d990524d7c05e80bb00ce0194a0e94d91ee60a4406c84cb279a4e8c09a84f128e903667b993f50522118c16986bb0d72036418584790862043c0cd846b027e51d44368f830e1e2aa4442834511ad1c3e7fd94bf1c3207bc3d290f088d715443f684ef0b1213142358a871f0511ae6728a5529621c3c1b38aff08d62cfa06cc2ff04aa03627c1cff11f4e07bc8554f738d761ae435982ab0d224b045cb847905fe05649364e199e0e3c5c0f78f549abb3a9c74881ef1dd12f4e5a18d5d16592eee8b88b2296273e0ca784b118d5a1a9414f868890532f4c588947f0d5a16cc3528829092a05ac34485e9277638640e88e0890531acc2d98bbb059e05ac4144b1197a608dc2d986ad0d4a3dcc805830a8e1f2be459c89ad16062c443878b12a013) (ReplayFast.packedGroup 6 0xd9463c835f01be051c2ea869902ea05bc34b826300e6117c66e834f2281117e26d890b121a136466b84d70caa4eec9b786bd187618c416c8d2a86cb037c0a384db1216243426c8cd70d32135c0ba816f0d2e0d9422f8cdd0caa4eec2f68c1700e60bac6768d2b0c621af222fc5d522820d241a88b8a832f0d248a0416b82d606440cb88e509b233846d5860908f2117a472c19709b2239423a8a3491cb13640b58197015e26241c185d50d3613640b781790d2e28d44b48c3d05ce23924b4c5d524f6174488b82d311cb4fc402c8b40902317541cf83a308c6015451a93f105f62d02213c5170b6d065e408816b032e135c1c1842724d202bc47783f906fa25a422a918511ca36d4a3a518582d6109c477896908aa0e7a677c36f2632189a4b4c42702d6204447786090c2a1aac0cb84d7070649a4057818b23de12a423192e1230a0e0c2ea869b02de05e434b85b70746497c02a946712d210446178cef144d25a64b48cef125d519e61f8cef146d4616a1985b71b4b32144bb8411192923be0cb819109ae1af4230849d07f1239647788e5081e207a408c4270ad30ec41fc442782d602bc0c8818b0706175434c817502de1a5c35986ad0b4a168c1fb845f08c20dfc2e2856908f2109ca198c8511ca28748f391850a0e2a6c64c85ef22820d3c60045698d6605ac0c88461070617141fb84a725c20f94359816b032211841c185c506fe117c1fb80af08c616841c1869b02de05e434b93b324be109c20dc41b1909109e2d094e3176e2464208881e883717542b48a2682d70e0c2ea869b02de05e434b8da508c6109c0b5841b08f20fec1d88a27196615a61d1805527e20bec596441b884e05ac1fd83b1286632120b5c42717ca36940b5847907f6106c1ff416b8ad2109c6d2848517ca0e0c1fd8bf107fe20442798505123217e4208816b103d20461c1881119e217142488dc11b61204632a83830312115c2548687291d15a61e48da50706204423c8bf125d615a2918c18102b915a61e485691b9136e627985050be536c66d88db8a2fb25342088b4288570eec1be810b005e10ac6784cef85ce4fc2408c3c9084e2f946d2838322fa0ee4918862f0836204428b858c9023135c6d88cf519dd106e1dc837d07060f242d0841b28662044a745231890a36928bec3fd29ae538c2d094771b914506260923122f936c61eb8dc899df1af424b8db8884f369423183830baa1a6c26c816f02f21a5c6d88479084e338451a85d10746015467793f09b6313646d5d43319252f962d283fe8f23056407a442788c611e451a8ce117e249ec5f28cdf187a0b9c31487e70e821d5c8a08b408757136426d8dab1b62347c06384270f220eaa6d2c3831b4a0ffca3385c523dd519e35981069b830df428b94669b4b36941ff4db58706145c2db8dc91b6a37041cb85ad192936961c185a129ba145c6d2839f29d33254a41d4831b9153761c191ef0b8a1acc92185a30b4a537428354e38706145ca6b8dc8a9bb53741e485a1073e106aa6ec8ef07620feaa6bc3cd1b55453635286a3229904f609e802ea8eb2edc1fc83ff0772064450485069b4b36d41c68da4a3df117422d81910d660ffa1b5d1ef06d550a61fc83fb0d6648de0c88460a45f195425644a787f20fec356922e894b129425386ad246d477e0a191de9ccf136c66547158e2a0fe232cc6590cba141a6edc5a107f9373e2b28dda9a9b0bec59a4d07815e0ffa678c6b308c133be16988db85ce445c61e479799de33c462d831119e51e4e00d802b01e9106e73388e487070e0c6e0441789b2136c66b44158ac251d21c1d4291b4a105c2d684dd07061e0c3cb94890829105e6e48dcf083650a41e48d1f09ba236c3c9841691b702e4683935f11b635320aac0df02a9519e2aa8506a88b1e5c3c154378b661af220dd4291b92347c3c99445083602e4683935f286e353220dc4dd0836105c2d483cf0b1215546d55437a86e519c6e75375852a4dd2a67c7950f1952c626e84db197e283c2d0949f8da616daa49c6d32923182431e5485804203d2a22cdcf288a5214a47cdc929130f6c68f48db91b63642a22cdcf288a521668f8d910a3235346e0943311b7236ca1bd4370e41520e2d68dc0a8eb022410854459b9250cc26e94451b8151b600b8068a8cf236c6c854458b5a10543c9c793286f1b6c1c18da48757137426c83aaa86b136466654339b8250a61c78da48707137426d8382a32b07e48ca43ab80fa0eaaa0ec04100dd504e2df824c875f152c1d751298b4244a4932456d8cd614442b653f5a2be13ac8ea53e1a59e32129edd44904260ff29ddc5e50bd62eda9b7c3630c161af29a2c08926894d76304863ea61f4c3c14582751e4d4cbe04894129c27384c9ed8fc0a62f25ec02c8a22a61f3c1c13b8f8ea5a3480c12d52c1949a01644cd5287960a016450045dd8bae17722e4c5cd0b921af293fc60d0d7a17342304cab887a3ef2654ccab180e1764654526d833e06844964971942e25c402c8b1aa4d3170c2e086bc82af06841a8808d02ad48d632584b30cdd44fe66e833118b9361e054913e9b0b361c6c2819aa257037c2348123225611428d7c6070c0a141a8d5c6d506064d2a8b8c6d3237a18142f2863ea2d717fc237862aa2af18248a6c45f03220ffa898d1572935441634a836ea203195432886ab08f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb43a681df001a09321f3d207256d0e0e0da807b0db1065e2058bae82f3007ca36416f8b7610920b5c4b30fe905a625a848c8247510c091413d828204f207bc0f709ba05a4a198c8882d303dc26e8169154e136c65f83830baa1a6c0b781790d2e0e7c23184791976331451680df1a9a4b8a0b4c3e709ba03dc26c8cc102d2131c64f84c902d6065a1f3c4dd01ee0e0c26c8cc102d213240b584fd0be617ec8d58c7309b632fc304865d098e327c26b8cf507ce260c2088cc30b3a106c35e43e789ba13646608139145a2cd417a8d81053e4f320cbd4890b1a37220b4c38301ee137426c8cc10ec204e40b588fb11f2136c65f84d702d2327c6d881970c22058c82681850356260c96784111412330c23c8e0308364cf42f9416981ee137426c8cc107d605a48ed8c5882d3137407b84d91982158c09c869902c606b463983e7198e16046618baf02d22f721f3c3830baa1a640b7869706620ee622f8670832f19646e084aa82d7137407b83830a2e05ac6d883eb193d05ae1c180f709ba136466085d50d3205bc34b84af1a3e05ac64f84c7098a2a9c0cb8cc718e60d245fc416b8706145c0b541978706145c07b8d1f09ba2a9c0cb94831985065e11b939f130505d69d98da481ef0fdc07b914d07ce0ee407b86a10706175434c817502de1a5c26d8417085648fc8f38683155e17cc66e8ccb0daa31e40cb8a328857105c26d83b901ee1a941c18cad130e106e36986cf0be5105e26d80f70706145c1f3851d195a36c43418cdd085637221fbc3e701ee1a942b480f707ee0e0c31a8cb308c61a6c0b781790d2e50cc20d43f7870603dc31a83e707721a9435183f70d9e17cc28b94e3082e36c2215c56b17710fde1c180f70c6a0f9c1dc86a50d460fdc34185f329c6105e24883ab08fd0fde1f380f7070648e46d885170d024b0a1f3c0f707ce0fdc26c84db19ae0b4c35286a3075628d42e888da87ef0f9c1c1869b09b205bc0bc869707ee204464943f787ce03dc26c842b082e338c36886cf18f60fdc66f441788560f9c25287f30ef61f9c3ab80f70d4213640b781790aca31ec20b946a8acb03dc26c86d719be159c5de442b87ce12943f787d901ee0e0c2ea869d0d3213640b781790d2e10aca3e8cde88571b3c36b8ce3085631ea252c3830baa1a6c34b8629072e189a215c6a10fce1fa43f987570fc21dec3388417a53a0d241988c191562317c829942f04860ad461e43f78706175434d816f0d2e16b467743e781ee105c352838309b2338431a915687730ee41c185c501ee1a9435184d909b60eac66b43b981ee1a8435283830b8a0ee4254818b07fd0ee607b83830d061a941fc83b10d3205bc34b84db077213541f38cdd1996175436986d70bee31e4610913f11c90f9e26d8cd919ba13bc27e8cad0b0a12921dcc0f70706171435286a3075748dc1ff40f787060eac1dc85c5285203dc26c8ccd07620eec1c183b90b8a141428183ab01ee329c1f385a107ee33c46688181021610442068985191e019c05f43e78b82171c26b9269227a4b6c3cb43b9875603dc1f38565120610ac5db83f90772141c30888ef17c910ae07b838312060f9c1d5851710e6334438a83b1194e10442068985191e02bc1d183ff00ca019c21547158706145ca7183e5194d15961bf837d0e290f9e07b9434875703dc733436586024d2a0b5c3db1b9103de1b2861702d60e0c26c84db19ae03dc1d58565155e1d842f985171b620f9a3b0c5c30b8a4eda2b2c4db19ba135c2608cf70aca168493484270be5159626d8cdd09b2335c66c8565195a4bac6e7456587620f8a1d5c16b09b603dc66e84d919ae0d9430b83830baa1a6434b84af0aca158c970866f0b7217143fc876112162abc26a83c90762477c62e83ab062d242e2e184fd0a2e136426d8cd723ce16322b2c16b09b603dc66e84d919ae21cc66c851d094a32b228ec3b107c912962b28dc881ef136426d816b19ae0d9430b838301ee13143438cad070a136c0b584d919ae0e0c1b2861701ee131465684c9155e1a1c485851b0a3a305c07180730949242e26c84db02d6335c1c183650c2e03dc24c84c5195a132455786870caa2d04252925d064a31744858c17066a3642485c4db12162434a518a0e9683136426d816b19ae0e0c1b2861701ee13245a08aae941f136c2db898787fe33640578411130d129669f83db1a1903de26c84db19ae1954485890d094a0ec46568a0f155e12fc6ce8b8b01ee4a3c0bf8c5d066a0cbc60b8c7906ea28cc9d2847f053e037c69c4b8b89b6464469e8b4181be28ca507c6550d1a145c09c910d0b8a46445db816103060ffa252d4010b8a12924b4c1430cc20c921b2c16b09b60d9451948e592d2117e401877b06d90d960b58a0f09b2136c66b838306ca2abc4728c1701c22d0466e910d232233b422f4b4189b605ac1c18a0f11ca305c5a0834d17712d0633284db02d60e0c50788e506ca2abc26c8cd7171617ec2e18b4123ce1684a3b8cad19b215946cf4b8b8706136c28b94b119b2367c26d856717712d0626b8cf324d1239626d8365155e136466b85d50d3205bc34b85ed2356337463c88e512d2200c3bd835705ea2cfa4b4c6730ce212bc25e856307cf32b41d883e691cb136c66e834717710d9626d85d50d3205d40b7869706ca305c2f68cdd22820d445dc436589b6) (ReplayFast.packedGroup 6 0x324c41b84771239353628184f109fe13e44454d4b920a11a441b4d3f8c16190269ecfa5203e086476643698d8a0da218bd267062d34e60c786bc9a670a7c07c458f8c160b2a127c0c70622093c2c791689a5704dc1904867a19a0f3c77243d3a1c243341e98ee490cb219c1c08864874339741d0472784a20b2c16486ab0e4d0e861d088e69a3b149c8fa4d0d84224822682ccf70052132c1d74cf7898a32e267ac37d20e133ce1be837f245d33be2c6838482f70cec0bd4ced86fa317a670c47d26621182471c2c103d123162c483848e230df41bf88c523be238a37dc6fb1fa5054e0d088fb119e20dc48284dd014e0d640968cdf0e22054a66fc37f01fe040466ec8bd24f6243266bc17f06e9333648e86c7123533160d6918a998337a46f28de099730df41bf934e995b101447d4ca9909213044824c938c12490a644c2251da5320e19e929498f70df46ed4c738272491248bc4bd0962245a62fc5a107f124061bf80ff0202240262ec2510411240645a927b1201316679f8f4509123d02402c64b228e1b042eb87a91009315e2eb8475287d30f623c949293472aec17d89a298770bfca084c218a2e16225fcc6bd093a1f625f2c6850cfe1af25eecc0108ee27aa5c5c3df07f917f619e85fc970317bc3214b5b88fa19125a9c087078d2d465958b3315ce3d8452747f3a61e1fca5a7c5510aa61af25a0c2f315c52be6140827921752bde16293f695b31b343224ad7892213422fac4ed0be92abe35986a50c890ef605883bc94fb53447e1850b1f8128d62f285eb0a0d28b67e686211fa1197636a865c941f429c79d8447215d2826368933488873d642218f52930f0844106892f8abe0c92494c08907c9242e2439324920709bc7c948f9a7060a8a477c405166923962c68555082d236e7d0861f1f49082e188931b04150ef61de83fc90f302bc6ed426ba2c216c2006c5bd04d60032408c81110f224f402f892890f3017402d89a490232b1c4ab805913851fd630a940e8fe7094c7e247e9892217423f3d32f12ad1bce379853e8fb317242194797892e3a2a3bfd279222d1dee36894148ecb083405893da8bf713b427e85fa8ec713849024761a40609823a1c1ab02c11c6e1ad80ff0e351cf651b8a27080628b2393c18906491c9639e87428e2b07c40fa862a8df707eca6f469d8daa16160d7837486cb08348e580270b0905ce0ec817286334d4c31f42b783c6078427a93c4845f1b549a541778daa0d920b9c33b0c9a0814117817302ee0c643b282b68d3704e426481628d33132c3474697841a0204a2b422f86760814326822f0e8a1d0c3ac876324aa0ada32ec3010c161912314c4930859189ea638f2e8b8b320c58d45b983b239222c2c4f509fa097c084448d891a3bb22b9cca90bba32e22b4c5d124f5159609281a724410f5e1ec83d71dd51476063941289af1d4c3e144a5879e3eea246c3db21e5117e3598355059d10ae2aa83c4884b42ac1c790a088374fec0cd44179d7e0f3c83f43af87c6312c1f543079b720a9213ac2291d19099e1338bab06622e02133c347065a315a129c1c1261e419c1398f588497143c84340978076072c37d809684930f6c77242098c160b320eec2530591076e907815c838b2a4c81e8fc304323baa076c3071a960d8c212841b01da347497c803b03ba34cc0e28d7125720a2c2158b5a838b356c1b18273038a076c5ad41dd860e352c68e803b25f2106c07684251ab60d841b1924b1ae207140ed8b5b04ea099c6e693c11afd076e0d98249048a07640ed88791c6d07161b18b4d048a2d3a076cd1d04c60c1c6a5803b01da4bbc0e540eda5f20d7c1b181dd16e22d3c1318425060e352c1b087210e4a1dfc3e481c51ace084c95d91cb1b52371c2a284170a26446c8c083af0ade4804198864b01d907160e28d71084a0c446c741dd838a35c41318d8f084a092c12483071a960d841af83111ace084c95d91cb1b52371c68e854506f2105c289912100764604390872b066207745a941c584c610941838d4b1ab606cc1b0836306be4b1468e8daf00760dec22f8d3305224b9c14c8d7f1b1e16e427e8dcd03d6472c28a81c51ace1c8439387d1091a12941048b52894b0cc417085de891b098c1b1835f16e20cc42ef92f51379117e1b1826308562b0418393291a9510ae1838d4b1ab64c9c1b18361258a36bc1bd83071a96356c68e803b25f203140d981c50e421b640ed8abc884b10946ad836108362d42212c36306c22dbc20dcd8f060e352c11282171b8e4aec6b3430786be106c6b88d5b060e35fc158836106c6109457b8af908be2b02183c41b1ae20c1c699848d053a37346c7842b0d620d843548185031a34740ae814b094a0c446b392bb0426371c34483e50cd608a420b8baa894b356c1b0836314f912361af823910c2452220dc41b255e35fa215c6bb0d520d7c2158d0526be4b1a215cd5b06c212342158ad6891b356c1af8dbf03ea2b6455e845f865a363a215c1f51b7d10966ad81f31b7d106e6ad836106c64b1468e930b261236bc97c8dcd1a660dec062844100720a0c2128d0526be371c20d8d8e884b06cc02281152525027e01c814b013d106e1b08363258a4c2c9848daf1b9a1c1c699441786c2084c6d483d51a390fde3489218849b069c0d4892e83bf15342b9400d8a4a0ac40f9853f0f76)) (q (ReplayFast.packedGroup 6 0x31ec1fa84bd099e20c4409882d105601741c044cf899e017c02c881a899f01ac72044bda33e01ac411881710c6219425e41719a9a05c4035812308ee0df426783a3236601540a980fd082e20dc47881a7024e0f942c0870b1b02487a267c37f24f60074012806f236e48ac035802909fe08448d98e0910c62194709901704323b0225ec05b1c850e061c08e4282e3048c0b888d8894f009400e8dbe87eb467c1d143a78d0e1632035c83707ea0e9c23b806b07420dfc93d847c87eb22f4171886c874f0e8c035c06b017a0fd411b83a687eb13fc169812309e20fd42c386cd06ea0e9a1fac37d070a0f94478406ba33e11dc03583a087e31b34a43406b85a601ac1f883a7874e23621f8c12302e31b540b8413183020dd2035c2d3024604c446c822f00d504c616f82f510b101ae098889500d6048c23c8477102a21b417188af116e206445a88931082136c0808059014a04b406f939880d700a409884ff042a009400e806b07e2217440b886310aa214c02d82051c650fc68db91b3004a007403582d31c110f867058e38826304c41d3c2f510d90ad60d5917682e30dd40c08157a366054a098c86d05a6236409186d5269604c41ba818105c646cc45a81538c160b3a098c2d302620dfc1be91df005a007407a817109a2212406f8f528263048c46c86d5005213fc32b837502fe08441934123906e055c0a98131123a11dc48288f1119e359c66f8cf7122a0e9c41081a51b5e0ad446c86d107c2048c16982e705e60dd445e88a702fe50121f0c131119e055c01484ff1a1a212215ac3a7104236bc41b81a502ae054c4788cf7122a04c4467865719be247466e8d67120a11dc36482f90bb6229c0918849285e22f415a92408247136409143a782ae054c4788cf7122a20dc09888cf120a247423b850309e213fc27c917b10920e9c36493ed11150e9e0ab815311e233dc48a8131119e45ec424812f106e241406f819f19ea23ec26c8cdf1ace11dc46c889d0da206bc054837505a648ca0b8c849096a2452091c0df024505a6210845102e244da0abc90502a604c41be837f07ea05a41d3891d02ae140c27885f306fe437c1be917f122a108447d837d06fe50a4486416987ea0fc428184f10be6054c1be837f18e605a4876917f21be122447688f719da0f821fac3f10a0613c42f9891d06fa0dfc1fa84a7097a133c2eb884f289612d486c90c508420fbc34f8910899f0dfc87690df09122114260944a897b140c27885f30262247446a88cb0bae12cc87644a78a0613c42f98131123a0df41bf91df094e235446485d722fd0fd6098837d06fe352c26843f18a0613c42f9891d06fa055c86a43a7898e477c4634169923a055e2eb892082a724140ab81530a0613c42f983c9026224741be837f119e477c26689210bae43b20abc3c902620df41bf8157119e477c2679209005213fc108415782ae33b465c83a702d2165a1d3c905095e12c465c891482d7322474a4169922a0e9c47d4157879213c427f837d1189054e1e48169097a1da442741318262054c1e484f109fe0df467741318262055c42441318dd205ac6398905122a12cc098416b91e2241425784c702631ba448e816b0c9a0d6466e8915117a136409883f5233a19cc48d8ced11f60fc4360864d06b211dc3db87b50fd61fe45d8941f05a636d2339ccdd0d8211dc64987b70fd62ec4173883687eb175c360864d0a0613c427f84f90f521fe4339833b111505ae482837f24f6242448e86e90d82193428184f102a617cc1ac837d0bae243466e891502d610843b890f921ea1ee41fa8c9311f633b448d4769895e31cc48b46e982a624820abc1531242051c65486e902ae20ba389c4dd1b49055e3748885113224040cf812d23ee1da4389817d02ae23d467a881c8dd30cf448e850309e2054c2f985d7215d1a7ea1488fe82d305a426184bf120d05a647984c111d5054e48e816919ee33cc0958cb9095e054c34f86e909e213fc1be8589070a23c2374c50309e213fc27c823711b21b24197921111e20254445469f82d20dfc886884882a705a41bf910d109205a467b88f106fe05a48868cb9095e33cc0c58cf7061e11dc1be919f074252541fe8821011e054a327c1a72935165e1be90ce82d305a448a448fa3763dca0b4c59702d223c4327891d0d9233b447d848f0b362272327c8f111b232b46ce45978dd205a648d8597122a33341ac891d06fe13643278cdd120a324c3dc869f0ee21d1c6e38d05117a49ec486842102d1341626c8ccd1926247466e87b50e12241423b8d05106e0b9c07f91dc82d305a4682cd051091371e28184f109fe13e467a889d1042458c102888a8b2f165c478891b082220822cbc8f119ea23ec6668597122a123e1ac891d19ba123c48245978b2e246a374c58106fa0f9215ac8211b5e13646b387570dd2371c15a8131048649844674dc79092359c410812f1b5e1ba244ac35906ba225240ac19f034a20526dfc06f1cad36e617782fb183932b66768cac9b6b23646d8c6d7269533761bf85ff0c023372484c4db09b224226d7c0a5113936ae0bf83269b530c84191817f0d420dd26d2c59b2645367611b88209b2310ec86c4d8f886e3d3a6c0c6c51241093e2df824e9ae30e5c8634d6786ba22726a5d1df119d324e2cc889c88ef352c486846308ee0e7c473447788c6) (ReplayFast.packedGroup 6 0xef2253c4db280d04a617d812886db0d6c3ae40d9897e036219bc2df253101ae1f584c7078d006e44d833700362224102806a866f22240de81b908d5035e1e481631f2a035a183c0af07f9006e0df81bd003646b4466406b8e2221aa00dc3371112226c0dc81bd003608147be8ead09e221aa015cfb104323b5a00dc8cd1112006c18381bf037a0c841918649026e01ac19b81b915261b1401587750fc2211c33a84bb1225006e00d86e911620cdc444801b113606e40dd885f03b213e47b44337860e222400d81bf037a0d1c1a885031a56210a183c889003606fc0de88dd060e0cb41a288d31a562132183c889113606e40de8875060e076446086e911a6081426c4307911206e40dd81bd04d73da47ee82191d4903ce3c787f6805720d41b6401b913606fc01581bb037a006c349826b060e214444881d90d860cdc6958323107a192425384fb10ee0d3c06e80f31e290cde349830711221b0c44d826b10a207640df81bb10fa1934253833710ee09147f144a7913621440ec859906ba06ec2ed888f104a14d430092831abe1d7a183c26b0d2613cc28084a7046e161c44d81b9037606f41838567097a19840ec8676860f0c1c13584f30a02129c11b8587113606e40dd81bd10ea234c0ec82051fba3f841128f62860f09ac34984f30a02129c11b8587113606e40dd81bd060e21d40ec869f113609ac25384f30a0208dc2c38693060e21d40ec81bd037206ec2474307837e06f419186491a5601ac157889b0b3206e40dd86c30ace0c1c33986779eee085c7f0430791360d740df81bb1b3e3fdc82d81d9056621a441d87b509761fe4929426b91361a4c2cc84f30a02129c11b8587037e06e40dd81bd060e01ac69586e9117220fc42b88c110f612ec1a886c30ace3fdc7da81ef04d50c1e2798501094e08dc2c3830710f619dc25e430791361a4c2cc835d037e06ec3fa830710a22244412887d110e1b0c32684db0cf2223c2ff87b70fd614d417d916a8cf306fc0dd86788e2306e40dd81bd1fba136626c8f7c860f13cc28084a7046e161c0df81b9097a0cdc2ed82fd060d1a4e2798501094e08dc2c3889b037206f44378923111a1a4c0ec88bf0dd2234419d876e8dd306fc0dd81bd06460c8435594028d2706fc0dc81bb037a1a4c4688d2b10960d4434fcfdd1ed2086c7fb4693913606ec0de820506763f72135c26b24a519e6180858e8cef230419d88ac8ce7226c330835103b220fa27dc50509e6140427d88268cc306fc0de885106a20cec42d8d2b1075129e48f84a7111206fc0de8351067623346958846894f2224435881f0372447c48c86d7094e211c04684f91d1d129e44d81bf037206ec0de8d2b119a08147ee8f7d03b2070c45d84a71149176e8d581bf03720c0c3c982a2866f0cdc43b889f067622aa19bc5db066e0d3443e45db91220ccc46945978d9e486a281c87f11ba0cec46144ff8df6534c6f044f9837613c475281ef1db113c60dd81bd04323f7426cc1ef2055133e16582c90d4604c2035c14300d512f60dc81bd0edd12e633c86930ced129e17e934a891708142cc91510b6111de35586a319ae0c921fac0df01c229c21d0c1f503f63dc21c0c62f0c6a1af21bfc5250a1e07bc29f437d8d661a9431e43298c0e14b20b8c1f51ff5048e25a84c119c501ae0df81bd0cc20ca2016c485249100a68d1815c804b118423e401d9a9a20dc014802500d6048c4538171003a0c0c17f88d9117a069c8988380803b048c0128029114e16a403584f109fe00742f685871242159c844401d82e2048c4828029114e20dc012806b08ee00b400e837f0c4e531c07a91ab11b21b2c2b241d5834e44c4419417182e20752014c029223e0092014c37d005220da1bec37d20e223ea014c263005a007407c890501c200a40abc3ef1e9501b602f8e0480530df47a64025804a21b40ab8029123607540368d9d11b101b61fa922b117a22740ec806c870301ac23b920c83ab129c473406d80d6048c23b837f11f6361c3a2870b0eb24a24486860908c220dc07e81a7024d009605b919f0746239c00e8025016e01b472b415780aa0e8c0ab417180aa0e8a0abc157004a00a427c81e92756218c459889703b205c480181fb236e3db20b8c029116623a444b81d92456237c1be83ef1ff1055e2818823097a20aa014c12302ae13c400e82ff03aa0c0446c837f24f601ac23b8025070201bc1d08639099e069c014890f10e222a4474810100be049c26c84b880530074012806f0052395c450402989e200740ea88d90b2e48ac0b88e57005213fc10891b3034e01ac0168025003a0df41bf886311c2220444b88df2956040419f81c3040a0d9c38887790ee605f43a08d8703ea3f2c2458fc882e3069c0358477005a0094014801d1cae2384440810102e1165e46c81a709e200740ea806b08ee165c3bb870b0a06049c092810111c2384c1458e648a07140c40d805910c5165e46c81a709e200740ea806b06ce239c26c850380be016c40b44d99c260a1c73244cf803a00941c0806f1cae20aa1c0c12302ae0c0446c82ff06fe49ec41b83a3034e01ac23b805507021ddc3858125024e040448080e111450e06035850309e213fc27c836711160cfc4534171867e1daa0abc91b02e2048c1c08156897b01744094381a33e0dfc93d806b0a0613c427f84f90322))) (q (q (ReplayFast.packedGroup 6 0x61a031c0631a9d00de0318d4f1a1200dc0ca82451b864e5c0fd9197273a0e2c30b91fc832b06546db4199907a370a0cacd091b06211c13481950d4e1ad40cc8c9d053e18f20ccc199022e018c35386b51b8618f43918833136506660ca8063033235649b3829f1aa210ec64e4199832a0b8414f819885c3063c35386b5193a045c0c3863c84d31a9c35a85d50c7906666e88d1508724e5469b41958c2e063c03182450d4e1ad46e1863d272e1c8c9b38833033235446ca8117087606520ccc03723f9065612289e4831f0e746e14187848a370c07382691859018e03184fb09c2061c0c793bf08fe2e5c69d883b1bb2342c01a8dc30a1a36340fe880d1ba5063e03184fb0d4e1ad431f418780c613ec35384e10d6a4b5403184fb0332065435384e1030e063c35a8641172e3612031cdc309f6360c0c384fb1b2a14fc3918d0903ea1dc401a9367048a066408a80630dda1cb499982b105c235d414b8d23017e24aa170c72303ea365408a8771006a018c376872d26660ac4378870503ae09140918dbb09be031407282e1028e142c26886871aee173614b88448a7f13841c5847d106d0b8608a872303ea1dc401a93970d4e061c03186ed0dea1cb43e193330a7e0b841ba8a1089f74efc2e684fb1b2a370c9df8245030e063c14e80e702ba34846c98d0903ea052c52246af8b76362a2e6d3bf1b2a061c0c7815d09c6137c0918dbb0b9a06646908d931a1236b40a580bf017224e41f78da689f7061c0c7815d024636ec35786a709be4e82137c3771b4d09a6377882e848b09a4122826f0de61b8c6c98285193a001c68884fa8dc71b8c6a746f38dc61bcc6818cfd050a33e2379c6f304de09a43db8849000e4b34692484984de09a4270828526c6366a3dbc26f0dc609a427093631aa51bce6e1826f01ce07d4371824504c6048c6dd87b71a8236542e380db26421bcc2858d568f6f370c13780e703ea143c9df86f39b860e743b8939709c232743db8e510de509be371826f1ab2368c14280071a4d20be01b804503da018a371c26f04c648546e8426f9b2a0a246c9426984de1ad4353863f04d213840cc8195030e063c5cb847f1b0909be13482451ada065435a80e703ae0b3c39886e304d209146b685c704c61ad40ca80e703ae0b3c12e801925450916122826f1b29091612182690d5e063c42482771af6453c1928da326ce4a946cc8d03006a370c073939703ea01149668d9b105e10ec1ce80630dda1cb492b8245140521260038d18906b00540f242699b2a0a0c13480e71ba109a66ca82831ba220d46ca826904f6098c0eb82d31ade211628d86b5032a0b3c2e392ad04b920d641a88451ab209f46a44845906a0a0413c8da2906b039c41a82d30dc520d616986b5032a075c16786a7108a18fc8cb82d30d6a06540eb82cf108a1a9c41a8641108f13845cb484585a61cc46ee8d4104ca352241acdd90502354a371c6e3106a34b413c8d2e906b09fc1428d7a8dc73514694827b1a91113e22788350dc6108a421c2d91845210642082ef05d2282a420c9af05d62c3241dc199032a061c0c7883a907f0a4415c8308907b0e3c6e948379b42369a41ac44f226920c66b58dac905f340c08b8d9a8e3316f48c64123905e20d441881230e32138423f88370bda30440398c9d01ba2aa241ac4e1107a2e5c417883f01ce06546e18199030e063c6c281f3106920fe41f883d105e039c41a8dc309c207d45cb8d0a907f20f441780e71b861384952883503de2e5c6a9483d906a20bc35386b50c8a20f495280e71b8607bc6a7483d8d4e048c41785ed01ce370c25786af106a20cc8e7868c9077361468581151a7520de4188a30906b20c459c483383ae33fc0fa8cfc906320bc9b38db3087e3652417c6a70d5e12bc34581238e32048c4178cd48247137c091883109662ada418c4df02462ac2417c7191552137c6cb482d807a5322400c017004e03e238cc4af26e10d661ac80a90e3247aa244c489087e32923d3c4fd09de16223b8c0471b4d18a62dd85bd1b664d846b9448fa75218a2135c48f04d505a640087710ffe1e9c0b4482b8c06502a098c2fd08ee514c16686a10261209e36a8131041120962da9436904715e42bf8506904315ec2c18792903f17bc2f38506903b26d45a284751671206e11b87ae90334d641304817840a40b48fb4743898e04e43a1462d976627242348bb8897712ec3164815835a1b4409c910d0992482a409c0b3005d1fde205894c870f4bdc1c345438d661a9431f454181c20bac234810127fe0d9a272c54309ca15023dbc0352639007600e8a348cb3007432c413d803a04f20edc01d03b51ed600e920e8f5300748b84793803a46ba3c7c01d23c11de600e93ba8edf0074a59476b803a52d23b4c01d176d1d7e00e922c8ebb00749464759803a4a023a2c01d244d1c4600e91bc8dd30074701469f803a45620b3c01d02cd1a4e00e91448cf30074887410b803a042a017c01d005d141e00e85068cef375c60e45cd87be4d6a249c5cd092610d233ac7510f321062339c0c30b7a17c2330c1a70ed501ae03583e48c53356c6aa81f31a85176e304847926ad140e75181ef1d9114060c68d3886d30d1c1b444fb807e34ca27cc0af171513ce88193e089e311e48ab44db85fe317226cc5cd0c5112f6287919483bb04140ee43bd8b46) (ReplayFast.packedGroup 6 0x28d61118eca937308941138ebc9367182c17f8b5a91e30d8418d88f0935b1beca69498d841a22a4348493987824f32495c229043e3ada491c4eb25e124867fb8e5503ea42f248fc91f0452087480e491fa0f20884809491d839e1ce427680170785246ea318b1285db269c4d682ed136d246657a89b905e62d2a48bcfcd03fa385a48ad1132131244ea608f75044a08a437d8de092233824247826f03c5243e19683471515099e1338c49067631c2486c34506a20ce46274907920e31ac19d8c4692131b3c3444907868e0cb462a49058b9a137c15549018aee15f434988dc9177184c16648b7917622da47fc085042923f6584864d168d23ee59a8b0914aa1374096835915b523de363862a918f11cc608419b86c2063c0cd88c691eb1e4c31e48f38d7a161a0f4d1bf0c7e182c0f448f1830e23b6068884a91d71af433148e9a77a3f02473c459073d17d628b85f50b0d238e2c1857b0c2522a600f88a891c317248c443fd87660ff2379c6d50de5237e02981e091bb184c0c748d985fe207c31f48d59362293c06e8ae691a70df4557881f0609234630582ff07e1233e366853e919b118ca3148cb831e09bc30981e891933b7c77483951bd5210e5fd88431421231e32d8506918b1d8c308850689771b0425d43939f720e4c7e048c3890a4d7423e48c198ea28442348c78917f00742a148bd8a4617c2447c88f1c0e046473748bba216377c08c8dee8853196421448b981a6462245bd10b1bcd22d626a8ad707c922ce223844521d922c67aa8dff072a3d2a309c6130c1e141a255c659027a12aa2aec55d031d18de3188637031d22be22490ea915b207c2a983809157155c28348a9804e043a31dc6330c76063a453c4fb10d1223608e888c91370004a184625a266061a311c89b0c4a42fc31190b68c4b188431290ba914b4dcc07546518b1a194428348a38da6207c450c7930c7d227e04a8091126d2276077875c913741ec83b861f20e50036310850d0019226634586ab0a5a1a4a44bc6bd0d4e163244ac5710709221644286ab07e1224e29588e291230f3c812488f823a04547af488d822a3d0a445ce3f291641ca444cc59195d122685190a91e76122485248878c4e329a442c5ed0d9a1a220b0c18b03060582440c855055521fe35586a10c7d21a643e8869151921f61a38345154121ee271913d099921de43b8347068a2ab243bcc7706a22a4243ad3c7068a0d1c52c4871a88a1062437c10f030d0e9e28b83a6851741ec1458f2c90db1214507486b8f260912434c35118d5219602285252601218e76983ef1da1217e1418fb690bb09bc0f4485b8f6a061a41dc6591075214e429895a90b32f7460e485782161182254c13d09512156068810e90a72e642048bae90a3042c22e40c5844e0312427c54509d1213696e83830ded212e26f825c9093101c6734847880e2a9a422cc01181a101c60d483d894620ea405c80b107a3bc410c9040907b086c1138eb0907715741e344a18942140241bc4a3078d20ce6638409131d20c632a8144905f13dc027804d00420c141b1928b0a7e0b8418f825e905b0894412c2231ded203609e83b70115202e7498fc704423e02404c13f027600ba3f2c94d08122cd23ecc08707891f0e3ae80be8463166411847bda6b217423dbcd071db5050e05e937b00de0b840a182128ee32d0c5918407129a341c59a413184a204c23b0c5d7098212e2029c05300a2061a2d1c18b07823e542d183fe8e8b02f40c3472f8636061a396c403175d1c8e13b87bc8e4300fc0cc471d9ea63d3c21e8f588deb02140c346f38c165022378c1ad239117ee0c387b50331170e28b931f0bf617042e186e30b0d1bbe30484790c891b9e37386ef023a045c78146ef9c1e04646fb46e79e12385a003c00724451b8e00388248703001c1c046d9800e4b4235ec007169d1ae60038bf88d6b001c3ec46a7800e2f9234fc00715ed106e003841a8d2f001c9144691800e1a5a32fc0070ec10fde00383f68c8f001ca4e4641800e49fa314c00714d9172600385c88b9b001c934453f800e4dba27dc0072759138e003864689c3001c99c44df800e480a21dc00724e9034e00380d28873001c3a24387800e4892170c00721ad0ac600387e484df001c8c94269800e202a122c0070d3d066e003865e8333001c82e4195800e1a420c7c0070d79061e003819a8247001c2e493d881cf26d4a808b38812f2634659406399b2101c65f403790124e32005c223012d001e6d380e71b5a0fbc2718baf000e00dc9af8d4f24de3482003cda701ce36b41f7826f000e37443148dcb0a22002c35c86a709c6370c2db838f00c5002e1e6854b07de1ae435384e30716370c2db93970b5a23f438e83870dce002c1d640e784de001c6e88629024636ec9be93891ad2372c69082210a9a370c9cb8d8b0f8a4452062d12100762022031c5ad1915001e690800700c636dc2708b971b8620dc9cb80e7006e091435386b50c2e191441692a51a9d018e06280070072018a062c07d00f620c2031d3671b6603146d380e700924b346c18dc303e606cc0eb837b0db21b94390872f097a34746a782b10b9a35ca01bcd09006e061c0319368830f1ad401b82d30d4e018c32084e1172e36da031d3bf031e018c270838b08fa0662031c063006e34dc08a8186831f063c0318037023a)) (q (ReplayFast.packedGroup 6 0x405475f82191f311aa6474890f043240da123c2370616206c20b8e1917a2309c6438a171636091c632467587de19d2312c361030d146e72690ab083307d47f843e19c820e6c84343378372146c40f81ce859f1a8c9a942cd802a007c88e81d084cf13ac27a933b03a1091e0ec833682d707d47ee40fb81f605ac1c883a3048e3bac81e821d215905ae07d82cd0b6e167c2ce922b046e16a472b83a302d6006c35686b304ce125441a88d900022a32133c247016e313c495850b04ce07341678eaf043e37a443280351d010b3e750821f1d49099ea3f86b3059e27d462c4247882a2fea0b5c3a31cae05ac405841528b20f941c2801f16365334489416b95260e8c72b841528b20f941c2801f16363204a6683ef1516246a04cc50f007614ec8f4809882873474123877c81f7050c8648143059a16dc05e859f0b3a1ab435982370b5203ec3c38861000205ac133891f05a618fc3c74267871e43ba0b5c86100021e1c1aa86ad016e10540b583e5070a312413382d30a8503ee0e28a7d02860b342db859d0b5202dc20a838502d643bc29180fb0c2e14ec3e0879908320fbc86940fb816e16a416685b70d7616740a1816b082a0e141f283550d5a1acc915823701f62fe4186800115ed05ae1c593e68287050c16685b7017a1674356823702d606e43c38861008200045db8543039a0a3c3ca832317ba31ac62e8ed082d7050c5a78fb88287050c1f082cd0b6e02f42ce86ad046e18940b58a9303721e1c43080410a860734147872682d70b342db859d028618941aa80bb017a167c35d86b30b5202dc0de841528b20f941c28085190a061c1cf84791152236443086a9184605aa312c38b27ce2e2a14ac21b044e3ada0a1c23724560b342db86b30d5a1aec1f08143017a167c2ce8625037221840208295039a0a3c3ca8727864631ac81082211d9d0a5635d86b30d5a050c05d80bd0e4e2a44020886103721ebc0848251052a31ac8108221101d1c9e430878706aa1aec356841528b24af41f28385003e021407d8187190a0e7c3ca8727052a215422b88868c4b16a411b922b059a16dc35d83e10d661ab40a18625188e4f3c59843e1859a16dc2ce80010b3e08dc2d483e110c22a4c35681bd003a1a221f0c6bb000221844388355061a0f849e78c73082a31343d78829172e2c4a639c3e501f63e62438c38b11d2086c11393e710e131c6016848295f70afc1854a6d90d204dc483486583ea219248dcf6f1c291aa6354891a905b3a5c4168ed49237089c1148fa88d53089c1148fab07b629b2166c23724561a8c35086a90d9e1b4c0a185a90c4a246c57b8fc30746468ca3f82cd039a2fec20a93cd064e518485642cd87460b3457d9088859b0b34167883504a2241c8564af7828602f457b936d09d613b48ea8c49082a1e3c48fc04110c206e448f81cd051e0c8c8568c6b921a241c03281da923f247c765478fa3aa010443081b905a61ebc084878f04a20a5400f81db121a42b2624c0b707ca0e1407d90c904cf21845fc828f0f2a0c8c13390b30f3e3fda5fcd0910f3e3fb257bc6251f85246e11b922b0d461a8435486cf0da6050c57b891b151b468c5fc8415074651fc6248a8d18b207349e6832728c23b3a546c2d315f60b3c166883504a2241c7674835839e1ce42758834923708dc91586a10d9e1b4c35186a902862bdc5fc841507462a34242891a97f30e8c5fd4af78b5208dc91586a90d9e1b4c35186a10286189457b8fb9176f2fe420a8bb698bb0884114902297f30f941c280fb1dbe4db42768861044208a48379023051e1e569e192bc883b1e5420e4af78b5208dc91586a90d9e1b4c35186a1028618945fc841518922bda62cceab043e3af2407d1d5008221840dc82d30f5e0424407829504a201940ed890d1d9d24ae4958ed8989f08841149020989308a411084152041311e20a8a92962711fc5894c2d89d613dc2f94bf9816e0e14598936d09d647545fc8ee118471e7c7534bf9816e08a453690a296633a4405b8a6d1f75189605b81c107c218941d18bf9101643dc20a8b3097f353449f783a3038243bc598841517f238e2598c3e5070a398c0fd8b1a8c4b0f8405e80bb0c4a3bc411190b08c4b07045f290ef07ca0e147758219190a019403380fb165a07bc9cd9043200a42448ea81e1057e18921f0c0b7044e2cc41d183e11dde37b40fd8b2287c34cac113821b29a207045fd841507c22fe475b4bfb87ca0e146424bf983f64bfa598c1c116622f9620a81c4878f0f1c24c83ea966302f405d81c107ca0e1459881c4969f089c1128ed09663089c7748c8500ca019c07d8b2d03de3a9c8ea81e12266061c15f8ebe82872d3c0a183911f863bac9b684eb09da47545988415207a087421241439cae0e2c474936d008213ac27691d51662050c5eecb8b176f40c41108ede97170e3c81d82211dd12cc6020886107ca0e14598828f084a50ec1334b318716203c5984391872243dc1cd8e6887230e3c1c88e7496b70e3c4054b4f969e3bac1118424969f0894212487190160e3c75b479f83620fbc438407f8a9e01fc1f7879f03612a560ec8c269507157c8e5490f9dca0e3476f490d921a243c541833b15292bde7678aa7843e3aba548d0891d7e088480a4a8d90360c2c6264a8b844e37ac0f68ea694db0fbc88d94cf0831209685c88251f9d) (ReplayFast.packedGroup 6 0x386a1e5d24906d21e145438bb711223b4c1e58ed69123086444848e981f64aec11b881b0616344c6bc821d1ac1172e07680fb023e15f42bb80cd017a16d42d982370b964f94011926511d2206c18586ba91db41cc762821d203123a600d85ed11ea1e4c450863b09c619548dc814508720aaa2e5c0fb046e047c2e585b300ca0784194839f0f8211fa087d349021e21ae45481868b9715f42bb85b50b66006c43586930e220c2c0c785cb0b820a9208fc0cd017602f407d82371102047c0ca927690eb21d43aa88e9068a0d1c55248e998fe0d4454746a983de29a2251c8e9084a235c43a4247882a4d649ad411f81f608dc066888125e616d42d9801b048e236447680fb003616d49798237019a220412388d90b6622b407d801b0b6a4bcc11b80cd1102091c46c811f00464f9405d80bd05560aec15e8251030e1b8c48681450936128ca3d886d194d091e07d811f27ca4994011930525e6033411b891b0d52091c40d830b1c3221a2354c0fb25e6047c98293e50046499448d91d504d608dc06688810b66006c4ef82ad0546207c13088190aa6134c1c083270d5229b24efc0fb046e033444092f30b66006c4ef881f0aa618da4efc2d301f64bcc08f930527ca008c932891b10f247541358237019a220405d80bd00aa16cc155881904c2134c5ee84630c760c7c0c380fd08d6277a5eec02329261aa4536886e9237006c6e0842b10320aaa08fc0fb046e033444092f3017602f42da85b300360194033811f11b223b497993051102006c2da88d90b66246c45682aa976f3a3c1ec8fb0923716d415d82bd04a2061c35e86e3027a198a08fc0fb046e033444085b50b66047c18588ed855a22b628b891a823f019c03280fb046e033444092f3017602f42d9801b023e0e7c45682ac91030d8495d890d0ba7351c68b82191ac5047e2da85b300360e7c31986390c76047c35e82ab030e163409e831f22c9047e31c84791101043e09e87d8819b047c91580fb0afa15dc2e980bb017a16d42d982370036043c18688ed007e03340b1875f22ee413466d8f95272247cc45d826b103638645a7c41710e1033601f830d0d0e03e41fb80cd201624e67c58af091db174c11b80fb0b6616d405e80bb023e15dc2be922b021e0c3400d93cd02ca24e40c4813719b61a1c7c588bb1036105c604410f821e4f9493284710d6312141b4c46b1ce5043e00d806500ce1d7c0ed87b5099219fc077935b005e022c95d91f30d4e061ca0288c5021d047e08f86b10ba602f40118bdd046e0c3407d92f323aa16d42d98189026e336c1648bb6823f1ac405d80bd0036019403381db169e03ec00d80bd00ca019c0ed80db0d62174c11b830d260a496405d80550b6a16cc40d88ed17f2105c5fb8beb13c6302c1b480ff034e047a5fcc0fb243248ac5c5c027269123b69358f8b06c223b421d46b181f6174c05d80bd0d624f949328b8b007e01bc026843b17c22ede11b881b061638645db4b8b81f61ac49f2926500464c142e980bd046e47245c58be198e208dc35488cd120e39ca5c5c30b04c20a8a358c0bd00ca006c03381db01f64c142d985b50176174c3af87b501de4b843588363030e0434417c47f073d1d2e054874a8eab12941118d5c894b129474846b1846e0c2c15292ed04c2106c0c388e710f5174e05e80fb0b6a16cc11b801b0d6215dc2be87930ba61d54589830506c6240444b882f23060592589cad90c7e19ec5e8475580361d7c34392a70d4d174e07d85b5017a1ac42bb85b3003615f43c994ad11a217b48da85d3004611f43aa84f701da21aa3aacb3108664fa48c145d381f616d42f691b511a2006c2be85770f2652b41f880bd0b660194033875f08f207840ed867f26ca0ca414885d30e211ac635880fb260a02f42da85b300462c4c5c583630c1614fc35e8755026e2f7690c815c8eab0d8c31486630eaa04e48c1815c97172c4c07d86b127ca499401193050b6608dc182825d1716145c2c685530f162edc1c68bd181da0e025c5c87f06462edc405c8e9084a085c4058223071e3ac2589c0fb25e616d400d8b1301f64bcc35893e524ca16cc11b801b1716207c2a9927101da0e0431b86a9176f241c4fa906c971703ec97991d50d624f94932826b00464c1405d80bd0b6a16cc11b8b31007e01bc915934901da0134170843b02b204e432f86b5054a29b41c6863327d211f2536ca6d28f621c2598c2ab23920982358c0fb260a02ec05e823700360194033875f03b61ed43588b31169f0d8c1fb4b31860a176c20d931f254d1ac697985b500361ac4589c36311b3182c35e88d88d631334077930525e6006c58985db2312106c35892ed1b8212b2589c29f187a03b420d44dba8fe136a57bc5c311412a5689e84d08c0703fc33041739996335462d8c3717c2180c0b94a938d7a207a546c9b5162a0b7c57f4a8b8a520f646ae4a7d87b20f2c7704a17832a03d2509c9e30cc22fda4efd4730cc2513a437c2e110dd24ae6578ca7096a2a8a48fce571645246e2e685f28987130c52a490f876621e21c6c38d21860e3c871438d871a35c2438cb1b152a2f42354c8e90d52243c10c838d2061203e6dc872705d20bc450947278e4e3072405d03b04323ba23e0c6110a591e667f38f9903de421a3cac1f303f23daa3c7c1eb20191c9e17d82f713bd140e2818e8c8d77))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed2196c0fb013203342bc93e7023d0c766f482191c610abe74c821d1f09066e11182171d69026604c83a282770c748f9411f9d9e3e9c10c9020813303ec06685790b020f242da801b0b5202f405d806500ce047c95091d503c209bc91582af073e04fc1f1813b0132061c0868105057e0b14249847f0a3e13dc1c580b7237e4c7c131832d0336088c75d8ee31dd2147428784d70a790cb60cd82231d7e07e4774419b9f763e3c7de8fb90cea147209fc4f7003610540cd813f076e061c8b382c50641066e33c8837030d026607d85b50b66047c8ea852b003602ec033806503c203341ef92a1017a16042bc826f0276061c0a091f3227a19e403a810d073e147c1e485a908fe0e2c05b861709a2051c76790ab01323e9a09dc4f7027e126c017813b22cd05060c4808b0cf1047e07d80cd0afe15e42da85b300360504309811e828303b407d801b0b6616d4066857f046e15e40a0811f865a11ac08f4141817602f400d86ab118a1e4c3d7830b0d764994042886a823f03ec066857f0af216d42d982370036050419680fb0b96047c05d80bd019a16042bc82370afe0504371801b00ca019c12985cf030e03f448786490b6a16cc04583df0ebe3394296819b1f0623ea2e7c189027e173c16845cba576174a08fc23701f603342bc857f028202ec05e85b50b66006c371832d023e0f8c2e5922b073e0ca441d8479004e021c43745cb8f5e0c2c1e5411f81f6006c2d985b5019a15fc05e80bb046e15e40a0832d0dc6019c0328581023e0e7c23c83290cb213440ed841b8f6a106a08fc30b023d0cb68f9852d0335050600d87930c261ebc185906c819b03ec06685cb0b6615dc196801b0afa184c27191f30be60d8c35386e30caa08dc8d1814124564d6c642947b252251822e5c141019a08dc39385cb0e4e03ec066947f23461bec0a092f3065a0d8c11b94a7161a2c6c3aa81e52456007c27d8b1d2692293404a88628eab529ca3f8153164a26bc17c906c8e4f03ec066947f23461bec0a092f3065a0d8c11b8e0903ca48ac72b801f09f649949a48869079652bc25281f71122330237dc0cd0df6050448f46fb81f60334a3f91a302824bcc1968363046e1bec39381e51cae229a393c141019a048c20a87551cae321237dc0fb019a468c0a092f3065a16d4a5394c103ca0ae4915801f269249941908be106c64bcc00d88d9190a129436cc1c318011226a6194ab043a1bea196c7270912050406680fb0b6a08dc00d914923460d1440d83e1065a244435586d8865b2c3458d8417082a45e41e5832d16091c9e11b830b01f612242bb801b0afa1e4c36cc0fb019a12242d984e323e617cc2be81410b6a08dc8a491a328fe225c59186d903c2007c27d922b26925184a3d8c848db317cc1358a8b10e1122607d80cd25e6078c2448e09028208dc72b8b1b13ea105c20a86ba8be7529c2f98e12891303348a484888be7085ca5445cb9cae2c9c1a38b0c891303ec11b830b003616d497983050946122431980cd2346078c0a085f30db2395c2e546d9a94e2c8a331c1a723e117ce06691a32982172c70982231359172e07d85b50b6608dc4348907035621ec0b1448981f6033411b830506164bcc0f181410911128e3188a92891303ec8d185b5046e524c31e86ab09120a4419291f306d2048c0734489a3464f3415584310ff621dca5394c1163d0f2e75e8f970432404a1a2c57d0aee16d43c988a10cf61b8a123c3270db224e2015c02b2051050606683a2824711aca60411f8f5e1aea087c5170be5033607d85b50b6608dc00d811f021e0d8c0918023019a0c340a085770afa240430984f70dc6138c33d825f1f162bc43938e1918010336091802327ca043c1b180cd017602f407d85b50b66006c305853f02822404271867b0caa051431f8187057e0ca20a0c0fb02464f94932811f019a08dc97991d50946220c7c18b228247047c066810f06c603ec2da85b3046e006c091830d028215dc2be861324561b8c44b84e30caa47cc9ad83cb0efe11fa0a0c10f023e08dc091830d01f64bcc8ea8829105d048e08f80bd019a02ec08783630e4203ec2da85b30c1614fc0a0910109c61a9c32a922b23e64d6c091846b28f612220a0c0cd046e043c07d85b506c6182c35e811f017a02ec39092f30b1a475428b922b09aa091c43a947b1f062cb209fc141027e198a129c3630cf200bc0c380d505a1091e98284152692091c1358027121a097c7d382530d522bc2087c11f01f608dc182810f27ca49941a28237023e0c1407d85b50b66006c2e585770afa1e4c58945cba53e03ec08793e524ca09ac11b811f060a03342e584a313ea2d3a2e5d22b26910d1640d86ba821f08dc08f8305019a02ec05e805501f616d42d9839f08c6043c40d88e9068a1aec93291f3010a23c48c74345a60a496435d841524ca47cc04288f1082e061c7c580fd17ee29c41a28a12821f48ac0338065253e08dc08f8305019a02ec05e80fb0b6a16cc00d85db06521ea49828881263e135443f810f2802048c43a84d500e60c14a3d888911aa221ca7c8998821f1554087411f819a02ec05e80fb0b66006c08f85770afa172c1b1861309c61b8c33d86550f0a4f940118145030e10e415682bb05551e1608f85cb06c603ec2bb857d0036184c371867b0b6616d448080cd017602f4033852d142e) (ReplayFast.packedGroup 6 0x2645c6801d0156026411b82f717822d644e481930d92069c915836f175e1dcc2cd80a90e8208d40eb81d910522dda00ec099046e2e3404c825500390cc61f8888484ab0bd44e4401d8156176c369809900360954915833106c6182c1a2863f056216dc2cf801c86632d645dc8b77175e07643c2928884ab0cb405585db01f6026412a89c917722f0c20f834306622dac26d8b8484ab02ac2ed809916b227245dc8bc316ee069c36281d927be0dba055c237013202ac5c6413f939e0cc44df40ab827e02ac11b83a104a91096a0c8bc2874300b41854391939215945e140ab827e095405582370616185418680fb072200042718a86872304fc12a80ab01321982055c237061604341b1830d003606ac05581ab01760194033885a815751fc8d180bf02ba13ec05580ef01e200ba12ac13f05a6064e12a809917822d644e48bb903261b240d385ff06de1ddc3b987eb0e821c546c3922b175d07b6a7a83a1200e07b47e64193978227245dc86c9034e04048f1413f846e02645c6860308a20b4c07d8099245604fc43886391732272402f869502da0e444848bc30cd6399209fc75f0c12180c36982d301f6026400d823700aa02f40c9863916b2272409f8565178610942d986e30afa138c3538693150e0edc02783288acb0d24362833114ca159431e8b8490e3026472e8b988ebf114423e875e90d30634280813711d51d7e04c838d17311a5607d80990b66506c2cb8bc306921b141988a650aca2e140d5863d81b64722301c45101320c165cc89c908e62eca0c9d4931faa49240c9830488a30cb422884a388f20e7a228c09913920b4c5dc841f074510960b68688883f040411b8099171a069c07d801b00aa0194033812717661c2438587a30eee0dbc34a86c508a22f0c20f8421177a04f432a84ad221a10548bc8a8686cf006c3af4305a53e21a43e086d3060a21a425185b6865b118c1cf413f86c6356c0ec8b7681f7218c07d8099046e04fc17b906c83d307a40fb81f11ed107a670881eb1c4904fe09f81e901f608dc04c94a7170e0cb44e182f506cd07a609f86d301f6026400d82370c06123c28e81d7009e0d5494f81e9245616dc29f85d50ac60d143248425170e2d545c98b9f1b0e1b14923413f827e0e8a29ec53d0c7a3ecc0fb8e528c7b07e40fe8e108a7b41dc7cb81fb1c7d09be1378e5303e23fd2137c1fd03e6389209fc0fb0da6026400d8237017a02ec03280670c06123c28e835523aa4a7c0f4922b0b6e13d4303826f0ac60d1443a8649027e0f8c257853c8c071b4c9af87870631147628e8f971ed207cc7d9451d8a3a07e40f58ff48a3702644e340fb8c0603ec169851a8c0703ec1d1454180f6031207dc60301f6150424240fb8a8208dc301830d0616118c02a82d3013218f49af936d051e0b3c27591d505a203f407d47f187b63b3a31ec60300ce01942a0823706160d8c05d80bd00363e0c8ea8afb09ee061c09e847f0c7a49ea301c099073e180a31ec0d30865150616985410c7a146e28d8367846e02640eb922b294e2e4c4e18b8706ce2d5231ec3a30a83150404c8603884a2e622a0c63d0c060bfc04c823708f2150231ec60305fe218443886d30fe20d5431e85b68c0721c41698237013201543018b8c90e302642318871074a529c5cc487188c6026444088708c7b0d8c30582ff10ee1b4c43d863c91034924316487b8b6616042e6931e90ef1b4c31e809910ea21cc1cf941a90eb1b8c35e85170cf61632438c4630da6006c11b929f10d216dc9af8f8290d316742cf88d290c7026456748379ab620dc0f881eb19f50d9e0d38d8722960d9a41dc5790afe2bda41bcd5b1a0207b46a1481b9f3e425c0fd8e44806f00ec01b42f785ee2e3c17a89cc85ef0bdc17d89c08f532b144d282df15811e163ad8d8687e31ea430383f08eff16742cf881f0a851d560eb81e30e4f356c13746fb973e270c5c38a5f28822e5233ac9c900be2b3a301c9c90c062dda331c5b710e64ed224bc497099919665ac8baf0b361962330cbc313922f045d9944d14c9095604c82548a832e344e48bb916d62ecc0d385408cb32f0c5c68b59159e2ee45bb8b850d8a0764a0b45cb89662ef229ecbc3171a198c4e440fb971a19844e44099813203ec8c38043002e4d7c11b9265234614f49e69179150e196229ec5cb01f602649af947f2346461c00b92650b6a08dc28c81cf008606e432c853d279a24341908327051e0a5c128855307c222843d746598b9603ec04c935f28fe16d411b8519039e461c02180150372529c32c81e503c213d433a88bb052e228424286230df519d632c80fb0132461c00a81e10b9614640e782ff090a03ec04c91870a32073c14e935f294e19d237dcb2518d2288417a888a8ceb010c2e58a0f191d196607d809926be529c2e5851b1645174e28688648b9f2ff477345cb813203ec9af83a289af26d420cce4d20da045479d432d865a394c7fa81f120ed0cb620c8e4c819b3f9c0fa8e408133026407d80cd0b0208dc19684d7234651fc72b853d803621a4483888303564f3421d80f11139135e07d80cd013215e49f3846b065b033426b80fb065a0264066857f0af216042da85b3003614f408f926523e6471c00f80bf03c206ac3098a948a7b529ca608b228a3b3f940f7907689af0f8c20a811e876f006c0b18165007e)) (q (ReplayFast.packedGroup 6 0x41cc143909a912f2164299909687270e4c5dd463d937636e455f44c381a2097a247c8d9117618f2124c64304910f8675e8f97044e41e2124c48f04920bb41f089c710363e7c839909b050e2afa1f0c2ed21062eec42c83938a7a0cfca464249891e0f8400e81af2316162c1c989c70492206c762909521320f745644249891e0f8400e81af2316162c1c989c70492225a1c9c825177621644fa853d03860d3446d83931935123e39c81cf0086146432181650d1e11c484184c31b72123a261c91916a2130c87049db9bde393c10e8e3487c3190c4ed83e1047a1b5c9a589f513be20446f78e6b1ce2393c0a8827d14b5277e4ef882493eb45bc5dd88592492234e6dc82f111a5277e2388369225213ca4edc64305da0f864ed89df07c20f644b849df9c1e38fc1118de693b720447078e3f1c960a1c5b549c194fe3e0a4d9c76907f126b61e382e086bb067c1ae4445935a11146c749ad9b223d4a4cfc7f3182126765d68407176921a627e88688693210406e884683470d240d1487780d621da480c5170aae4e3c3b9890093330e145d24411882251e21ebc3d721d60f6c77349618b6e21cca2d493997ae2582491c581048114ee235811e807b14ec8fd803c923f00fc0ad8159000d036606c8aa89237302460d84031819244685090a31fe201fc810490f9e3a3c5479e807f1e7d243607180e113391c4603380bb0d2d0f3e38883cf094903ee07d815c920f240c773814f1d01240e0a8814b1ea500f601e81ca92031a0433d8890879f35740f783cf21a123ee11c823a8cc7198c1f2422d812a08b2416c189246120968538825045220b23cfc5ad0f3d225660e8895183a2b7c17389a68c53097c3d5862891e34f741718b7a89b700bc068c0d109b5210e22b839e8e3b210c2c54693803a22142c5443f8f821a4a20fc41f0e3a112421f489585f62252475cae505e626ba474cac7173a14d45cd48dd9e6a3e8413990508d7b145c35e867b0b0d128625083f091b32d744dd82f5157d2356a3485c70c4b0354068862504b514ce60e853315ca14d460145338a7214ca2aec55d0789234e16b89fe918b36e416c8b0091770bbc17489c0916b1b3444d48b391662f0417982f1134922ce60e8af105f627aa426c84d1ea9229e50d8bff01ba2a6244ec7ab0b9915762ac855c908351c451b480f86aa341a217c491085d102e5948b2f08162512402c80512063eca31ed3e313490dfe1bf850f2685166e2cd88410c7a2fd2176c80f05da227417c943c913b2d0458b489b8a7e2172122c01b048911a62348c16912f2d8456482ef1389225617289da86c70d8c30586bc91230d8c46e4889879213542e748879de6052c7ad488580021a9a264c4c902c91ea617d82e3187102a605487a8910311fc3f4d1170fd249ea43dc8c129f2039a054c0a916e20b8c4e0403d807600f4740487992fe327c2058cb090ef22d41f54871882a0f9204ec50f0139211e54d884715650b7616e8afc83271b340c94185830a0572434c4ef0b0d218e5668ad5134a2b4c560944714811fde5a187f71669216e3b483fe909b43c422490e89087145c34086bd0b11209e8b38712904700648cc4805900a0a141368f2a900b41641398f468f0b142c8934169896605a23b1c6c10ec5076e00d81da8ebf067c3af4773803a226a32dc0431a1d095e32d82568ed70c0441347278036208a389c1d70e4d08e600e823886bb0d74389476385ce315a3afc101225512d625a88048d3f0d8c34f4759a85a1d6238ac01b0ed51c467fc83cf1d4d1b26374852c8d2b0a141438f388d1b02d40c3467587922252124c24921c9110e33a88b3088519d687090e708923d42330cfbb1ed63ee403f8f7e878f0f1c1f242dda2720b7232cc2e905de285231ec2f513c1180e01c884c8b9f29f42e7443f887e437a2dcc4f5003e07922cdc84115c90f6684283d91d7d159623194988a37210c28d89eb05aa27ea28dc2df05d62fba26dc0d5030d095e12b832285bb283416e89f686d7006c3ae432f86d62c0c1a4832f16150dae52c8e231495068e0d1836a891f123c4cf436b8d8a0daa247ca3b13d63d8451844519e523d0c7d7827320ad0d5e362937706ad109e629847318b510964cf8a9b08e62aa220fd0ed23621c721f8c0d30d690e863048ad887230d0c56a43418afa1b3c38886930ec50bde462818e84ab1b3c346423780864dd211ac1e3124607820c9c79311ea19ec0c7413f80a6079207dc13910d102ae5bb81d916b102665cc8099139102a617a82dd1379007600e8862813311b45dc401d813208dc5c6801d015603ec11b80990152064c11a813f13922f045ac8b99150e299436485b906822ddc5b5861528a908d60c98099084a03ea0c9c01d0152026411b82f7015604fc0c9922b13922f045ac8b990d9216e402f853916ee391c086941b08be165a0c9c1ab003a02a428d8099046e0bdc07d89c917322f0c02f8564827f02a404c823705ee064a054c0ab01f6026400d813f0152109209fc6d3066204fc31f85e50bd64854374848f068a16da09fc6b7068a0b3a054c6d3003a03ec04c80a905ea0ba416e813f137626f461d89b2815302a400e80fb013206ac5cc8675072102a636980ab0132006c11b84630c862abc9ab916d084e16dc35b86070c0a18243058793068a3704a7c855710f249c432c401d846e) (ReplayFast.packedGroup 6 0xcec54442d785ae234c44a45378a6e2cb208dc11b1659190e1a88a4480ff3e6c7bd8f6700fe3e7231ec4630151188e79a8f131bf50f76844908507ba3afa0e5c513225e072a1b6c2a525ca0ab216bc2d711290296052836c8b7352ec647453791de253223acc1d08ea27aa256c53717890e964e78ad505c62df2174c74924010a0e4a1808d14990826068825c823b1b5c439411b823a09d2066c929005d02a60668acf0506046c32185ed170245b4557862301da033417484ad03a20a5c8aa801511361b541d29083015208240c4818102ba39742dc89c2850703345678623019a0e9414190828c4703341d283048233188c9ab86070da62abc8b6853f023203340f184ad159d188e08c801d019a0e944088e45159e0a0e72e89c305f62e7208cc0cd02320a0c9ab45b9970e0bd437d44b98942061a08cc0cd2845045647881191399033608d85b9056a033408a948129da087481b4115823616e415a84b9019a0da44ed9187008623b431181fd022a0e944d7411591da04544ed46239dea42dc10e90448b73033472e85b88bdf49941b445b9819a12b41d28b22822b22dc4468115043a3c82278c095012224d225cc0cd21ca3b9411490a6895b3fa425c84ad1c4d12e60f981f11cd912b60fe81f1200d123e24784ad208e087485c44ad84520884813448f9d663bdc10f8ed488ef02e44a142e985d2206a1f0c3e1076b53ec0fe81f11d510e763d48a30819b03341ce42b5856e23ec09891cb0b720832117c05912fd046617d82b4819b08bc00d811b0da6033432185ed0bde123c0e89155052e00649ab916d0c12182c3c992fd10f646ac1ba847702fe4af408c8a31088a135426883b50959033611786d30036046c076848f0c86179c2f792bf0dd200549ab916d0c12226c07380cd210d123e11793570c12039c32e88fa884f2c8c4da846d167d07de00a948483d31a7447d411d9c5a07a408e82291bc207c4744411d83d607dc1138de28233047408c8427116d0d8e2ab86d506ea0d8c6d5865e863b088c18e4465a03638bc0fa8fda87c33b246f381f51d4509d613a83e1146a3e8a212c0d104c108be117839d874a11c215ac2e513f509d61f089b904e908be08d86430bda08bc51d8a31074a28742328a330c12191436a8a11068e5192117c4b9045e159c1d2848e845f12e432182b502360e9411784f122aa14f41a88425235608ea117c6430bda2e049c7822f22aa22dc1ce811d0232109e6fc821d1bf90e761ce8be8845f2e0432185ed271e161c21386e70c461b9c32185ed17024e3c1174427853214f43c5833b084d188e08e811903f23812278c88f1e6d12e608d86430bda0e947c8448f992a11cc66842b5903a0ad408d89b5023a046432185ed01ce2d1c30486450daa2a3458a8c3b222e0d1c9c58dfc856b046c3218aaf0baa17b407386090c8a1b545a180e7136a2ce45a38b1508e6159c0d3949b068e2c8c3ba83570fc223f425c84af098213c452a82b50fed0e7610e888a85e70bcc57842db9b722d1216cc5170f4e17e216bc2d7136e0b6c4d442d785e62312146c9bb00b2254a141c6090c5909263b48306845f2fa410b853c82370e9408d824902362b3c08d8b6b045e046c841848f118e0e4c36a8d3e845f0c1408dc11b05062eec1178e5d0c450a0e146811b050621648418c1d0c4614e442c8e6d03ee07c431e8a2c85070a3408d82d70506420a16bc11b08e10a3608d828d17762c8c45d94ee851b485408d822f051a2164174428d9b72188c90a82f1038611c433688971c2d08bea5e811b8c86046c16b8af102360b5c16c411ba1060e745918643023612bc90a8aaf22da382411786d90cb21754373828d143e1b543668a0b1106288c9fc946f23da49f2117ce09106e01cc29e8159045e056c02988b5110509264e388b32105046e124811b0d9611c446388bb95e226d41798b448c47188c6dc8a2105e22782365d4bd0237092490a88bb11b2046c56383051035046e46c8249242a046c32cc6d316460a34704411b91b222ec12492150236206c591411b91b22c8c46c86d911b2046c50e428da2da2abc29f87548237092490a88bb1c1e23642ea811b022e3254600865918ce0cfc365828d06dd236645d94ef11760e7232ec6d31c1245b432e48c7a42a0ba245dc24911760b5e90a82e905ae166c32cce0922da2362174c91703ee07e473642d785ae02645b5924907250b5e16b88c713d50b5e90a82d705de0ba47048aaf22da23644f988cf0cb1236636a865d8cba1d5232cc659069a14f245dcaf105b326d416c88bb0cba2bfa45dc2eb16290e76720839d210d0a0e459866d1b720bc41418a21112f017449842839ce20a041418e171aca3802336cdb9003a070c1788a21147a14dc7368fcd03e218f641a90068c4723ac59245338daa19b21c9c39305de0b5c4de4393934a0b6456042498c8652f43218393049214cc31189c711b218f2311c89710b230743118a2d04463bd40fc862115ca0e6c738489791b22eec6dc81c305e224c4510805d1c3e09f470840d581aa0c9a336c6d304810e4e12483930a6744b40e74393803a190c29988971176271c5dd83930a7a070c0d7834d1c1e236c8c58c9b00be28fa299c01d05da06bc4fa918b11b230742998623145a43fc73690fb0cda07dc48c48d995f23ebc13e8fd085170a2c7cb48bb9f3e))) (q (q (ReplayFast.packedGroup 6 0x1df428792d68f0b032c3c846c587b61e12059c0b307f516962d287c08ab7156c8e34673810e20f22bac1bd11550d6626e835888df11bc2ba459584ee19ca25fc4bf18e9163e2c78aa88b27164c2ca87b28c4f3b7481782191f6d0abe3138c0503e63fea0cbcbbf032e256a13ec6d1113100ae13e82af005505460c481910d89053e2e88151029e39f2418d4d51c211ed619a8ac28c472d9453983511829096e3da816281ab097406a825a8ba33cb483a814d1d79166e88b847e887b1744311859b08791a562ab943923e5135e0478ac888eb235c354413382662cc21eeca45157e0ce4570428b8aae47cc8e3820928710a1e26b8c1084fb066c015427b88ea304213cc28704f209ec42f8f0484f709f413d8f0e850f0a2c34a8fa505123c0a140c287213d09fe35183dc84f309fc13c82811e9109660688258814b26445218a53148e0694052475f926a252c49f894f124e252421086010ebd1bd629a86f48fef51743fb427184e2530235bc6b71f8a14347e04827835a0eda40dc0b107fd204e30080ff27e10d861b0825887fb00bc05883fc848b0ca412241179e76045c72647f7999e32d23b1c76306111a360d681da883726144c784b313110e4e1c98b3881e303c420d4625887e0bda280c29112d112e6442868507b912c630f85de88cb22742fc40d989620362208c3fb07f202cca66405380a60afc346431f882221e20aec18b0306057215ec2bb057a0c7c280818684e312e4312827108ca3d940fa8f928fcf09b4834426780360ec442d826722cd104620889830806262a3f2d17d165902c605888128fb30ffc058842a88ab115449a47d78b7207b23dece2926b51ea621691891716500225cd4c10c4a12e23bfc15b02b2061a3b4c30109091d8e23f872f8fea135493d46f58d8e1f5c47b46c58116042a18fc187063e130a35bc5150a1e43c221fc6ad087d190e5798ae908062b9a31ec82703c917462e88fbe8c4b09b41438e3d03f641aa2cdc1fb0b35188e72f8fbf03f643a2127d0612072436412790ce8ba332ac7e2443da1b610f4878459b9cb610f473244d789ae302206cc0d9125515be351856e897f4ff463644b1925612c425f8ab08b1f2adc2598ab08adf1aac35982f68a370a441ca841e8943078c46f84950a5606240c584a108c1135e2588c1889ab17449ac88388973387c7eb81f51ef1119670f82711c1911564a8833d1281106618188fa87bb1aac35986b705ed0f662aa87d88773189412e43a585fa23ea1cac7bd25890e4e5a2894d136a2bfc5a381a50ec50e461be884b0fe504360868615097249ea0ebc1e30e26195c0eb8d5b03c6078446f8713003e0084418434586720d4462a433f9cca432c1ca90f086330064013937f03a10a9e2608a5485071da4596416982d248d2133c18b0641091e1418ac683e3020437a417f952e227c3f3415388aa1ae208dc8711899046608c811b0da607c40a9818106ea099c1d18e570b35046e08d81f1239e046c0f881190da6485418c411b84ce07c408c86d30036382428d835f01520dd49a5817f023616cc1a2833f054e21fc123841511122cb219fc01b0a360d7c1a286d31075046e0f882671c120cfc08c86d3038a3824439811a867f0e4c55f433186c6138a153c6d30c5e21d2133c1190c7a006c13382a7066235fc1a2433186c61b4c198908307ba18bc33e832f81da063a153c2a704ce0f24197851911c90cbe5888266854f046400d82a706da046419782a784ce07c408c833f07921b4c9a584d507b1099e13381f1239e046436982670b6e16742cf83370a85099e08c801b04ce0a9c1b6c0ed06890d8e00d859d0b3e22fa133c1f104ce0cfe704906d067e2afc1c88ac484cf046400d835f04ce0d14197c32f066321fc484432f8da6006c2f285eb0dd216da133c1190da64d2c704906d0c86099c564834d1665099e08c86d3065e18fc2a186050c0e1c9c133432f86be170c153c5a91c1241b413385a1023615ba133d49f023107c60f881190b1e1b4c305863f052e0a64468815303020dd41288e090312057419784d683e303b40f8420f8d8a0ee20f8c1f111f507f64b484cc83e3046400d83310efe1b4c8d5837502fe0e940f8863f10fe1814303872703fa38241b68327082a0e8c72b8889163507f643f91870a32083c00c88a106c60a9a0f8c3a5023246ac054801b06621dfc28b83810aa6228c0fe81f1159e046400d877f01520e048d58331136a099c107872f08310f860468ece84cf14ec932813b1baa0a8a0f8ce09052e099c6d481f083fb006c08c85170aa6228c8d581fd1c125394107826707c2119410e8a650296188a278c4f1149e02344a243a5823209be00d877f293d07c613781f1074a1ea41718a5d067a2dba3d4c993067a26fa1daca5f067a2dfa0e5c54d039507c61da826f043a07c23bac48501511da6207894c82330e8c24281188e931f9459141fd803a1d244a64141832205020f8ce2103fa07c47ef47499d7e02e472046cb9b6223ea321cabf0c862bd219fc6cb16320cfc57a472f94aa0d445a346fb9d9e408411090ac8dcf0f9499683c7064d1b6642a872e822b04545674675838a2b3a08dc4150cea0f9408d8ac88adf4054844821f0a9a421c7208fe70a1614942b791e522311b2e1a6834715c519b61ba88fa8cbb0d4419d8a488cb30ce4631464586a2) (ReplayFast.packedGroup 6 0xd7c02180f9032a032405d83a31645099602181af06be1a5a064c38d071612141c6863306060e2c02180f925620324012404384ca2b3c40c8265007e010c2718b2284cb00fca3f826484e317bc4124265903200fc0218017002a09c4418826505fa492423387e709fe5304091822924ca3dd23f3c043002e00549a388cd06d1119e00e849b08ce07b485b8fcd1cba20fc3f38b5e84cb07840f694c104ca271a418c271103200fc0218017002a0c047ea81e103da5304132809884e3206423e8819007e010c00b8015090a0c0c18086330c72078423094c1227609941388b6a903300fc1d147f1860223ea227d083209e3f9c83e90811c32113a2a0cf991d7e150480a47ed9cf23a1c10d8e768843291457589a715da2bbc06f84211e810c5e18b91d0880f007463e801d10820b7ca4b840718511ef630488568f6b441c84242a7854e2ce23d5c0710151071e01d81c6886b172417b843484ef09dc9e445a5856a484a1a0c4cb02c90b062d2834083c70b040f147a98606121218eccc1063a20c2259cb27163e12cc590416b924203ec110816b20550d7600e89a515a62b0c5608ad514822af45688acb0d8e1804326812d01fe0d722afc211041a157c9e846ed831e0b0442e4691a09a45dc348440d881a2e62234c4691d06221a234cf431daa053485a438388c627ac13d8c1126d6182423442498b121554124406180c20e0c3764349803a0d22014c1ab005110362068ba48eff44542d687c6881b10345df47638b5a21923afc82d0d2210ee416843a86370aec18d81868e5b115c45c46a982963baa0fed26103f90dae1b5877e8cc3471c497869084cb12d49328488849f4214854906104ca093a269c4d3165919664ce8b948ad315a488b464586722fca1eecc43186e1304540433387ba0ccc3da8a40801b003477482292155003632282291d7e3bb4753800d1d7519167f890af20aa003483646238452384218dc08506364bec261420981a208222eec5dd21e2144487745dd8a16143487944bb8f1612ea2d7ce3b0736418a1dac695271d0d161da834515420cec54243b5876a2e7a104c2090f560682256cb2319a6325a24dc4ad093515ae0f58ffc895b23a4a1384ac8a5b2d845738bc917d60764135416b82d638c2283c6ab0d421af2271ce131192088ca5344d9987e101e2038c3489a71fb459144bb84ae141a25bc2291d3512d60e282b71225126e5699427158d0a562d782951d3908b62b5822c852b0a542d7446f974a1cb45df424d849a11bc0d2896e892702e44ac44758c8a196455d40ab81562b3a237c24d14210f06499835112490e4e3f890ac86fb0d8410e822920790d865538eea81f703ec76c427da07a01ec775425d83ea40020f3ce631cb20f546f5419d8f521ef20afc19d02be33920d0c3611095029607688f280a7014c05281458c720e7a052c053028a1b340d08053074623ec18080a50012208c0a286cd2552473c0f3837d072223843fd8c1083cf014c1d188fb060202940a292a90c6608f42be85b3253e09120a2c05311f61b540a281a188f252420a2c053074623ec36a8301014a002441192a9239e068411e85b3109605120d0c053074602941cf88fb0daa0c04004882300aa4aa48e782d308c618cc0d085b304fa2384425841f0fe628c45f68bcb181e25940d281d9251249448e941a18012208c8e788691df2462412e81e7034109f637185b3253e136442581a18e1e267a0a2c7f315e1029620c8053847a16cc2da80ed00a6145c00d80a50aee19ec17b882e814b014c07685b51159014e2d981a1014a15f42bb86cf0036014c47d830904fa19fc448405381da0e8c0d080a50b02013c44986e309c61a9c32a88fb02f2208c184882706e210ac0a283f900a50e1e07682f683430e7c052857d0aee1b3c00d80ed0b660e8c1d2929f026505a623a826a8267189423f40fb9bd207d475240a5873e0e8c41180a5243203ec1d180a502f249943b140fb8746029418488fb02f249942d985b506e203b4411846326be0154169856323aa0b0415c804f09ee4bcc38980fb0fe630740998053016a19cc08683e30936124c0d08169070e0e4c23589f113d212d44f34169983a29ec53a8a7702d229ca1c9c7f3070e52fc23591d701be086478e43878c460f844b241a1983a2d945b6895316ce26ec52d85dd0d820684237413389ee13ac1338c5e814b0e8c47d817924ca0dc4076882326be0e9494f80a501b6469c01f838724e61e1407a8139075e0f042e78ba504d60e4c49c81d9185d02961d188fb074a4a7c0bc92650b6616d41b880ed10464d7c1698905055620640528727085604cc26985cf096e00ac8548a6114fe2b22052c5b3104603b42da935f0556197c1218905253e05e49328563071613d497987c10a5a0f2421a86ab24b60c9c9388bf102562d4c42c84bb0e1e1d7c41e80a48977198425d89468cc31984354485990c61c3c5318a7f12211aa6135846b0d523eca330c26b03de19820b4c6c10bba17fc0b444bb8976294242ac46b1f4d20f6046846b1d9d1d7e3af894689772cec59e84bb166d05c6a62817118090cce1a5833314910a9e1538b468fef1b0433744b78fee2a8c55b84b71561020610a88ff010221aa41dc985080a32ea0fdcdfd1e8e07ec782483991f20ab241bc6c70d862aea3c8c1f920d9020e041885a8efb)) (q (ReplayFast.packedGroup 6 0x462c0308a3900c228ec03089c902f60b9403089fb02f604141a8833b11f602f4178801b00c20d7c05d806500ce04244048131030e265433c88010de104260308a04820b05ec00d806111f60b4c05e80bb00ca019c0968155020a076c0848651099d04b61ba86a110120c9c09883250d3e218428e410585ca006c47d835f05a602f405d806500ce007409689d91342281c4fe820523ee205c0828767145e1cfc0ee822d145104b636085670a6a04b44e989970b3216c43ea87e10ec2280a096c0f7025a275a0aac2f1003a22cc4e889ed02aa27720bdc0611369055607b812d8ace1b1c2cc833b0c9a0edc30d848a80c323ec09682fb05ce01840aa8b0902622bfa030c8fb05a6536c09682fb168e018409682fb0d82006c56780bd00ca019c00e8a5516862b6c12d84af02f5018609682fb11f60b4c00e814729b601841538acf16862b6c0bd8b4682ab04b417d82f2825b0b6c115815511f60b4c00e94db04622d245698b4b0672159c361812d167508c616988fb29b633a400e806700ca02ec05e82d311f60d7c0aa822b29b6006c171823117821b0c19e801b033e0b4c2b3812d073a0a64187835f020a08da14cc5670d86051c927817b23b202545ed4237861e077465e881717c508c61878bc517ce33ac622833923ee081408287670e7e1d1c1169201196e0774664422b85b608ac1718b44845708ac47d41dd8eca08c2082c02703ba041491d87590d4618f2118c02f07fa0ecc0a0845e82ab23ec0aa8b451b720b8c115cc41026231820aac8fb05a6019400e815516922b745698a57198a2d2c361817b095e209a0aac30f11f60b4c03280671b720554115811514ca20a434684cf0c5a08c2115c2d329b60b8c00e822b0d1a4d2c41386bf095e33a419d851d046e133c5e7817b188908c623f865b0fb505ee2cc856702f508ae187801d157229ac23a89a3106e08143268567091607e40f9822b0e4a08c20aac2d311f6536c00e91d5056a13ac77c936d0212299c55c89a3052a159c0fc8f89040a29aa084c2d300ce23ec94f806523aa14ac3ac802709d64db415a835f017a1a340848298825b19340cf812d09820552328c65b0a390ede32686c725361f4c3fc85b10c4219c2152c66b06a50a6615282ad1c560b141b583b682130a6447d82d3017a007434e837523161a8c084811517120712084cc2d021117d647d91d523163be223bc39b08ed154e45481f083c71aac351871303c50e9e34383a7260a4bcc2a892e10703145c2a983808adf1f649ad445b8ade116a2a9c5530ca108ce28b8233286218dc2fa46278eb64a0a302c557238e02fc0d788fa8bdf445c241455d81721d8a2a2c01724c9145637888fa89d307841d293f489c7098c1fb87f2894302ec3a24353a56a0c4439d876d06a511a62ae80270d69059e0c78381242e059a233d30320f902c605883fa88b306ac033806503b506160c6818488af0c443fe443f80b62512065c6d301950ee61b8818682a30da40a8435d8432406a145c28b057b0c6c34a42a195ca048c5af419986be010c0cc41fd857a0ee20a8c16508d2299209ac687115904961bd86ae82171e1c05440f5803a01c2077c5bd01862292065c63f0b6e181430387268193155461040c1808606bc1af80c10d2d002e1b9801b00860d7c06480ef0606002c0ac813502720d9c242942510a21acc35a400b819603bc17e929f053e0a441318043003603243ae844d039a051c02281af06be02dc21c818700ea4f941c580f508ae1adc6ae8f8300163e3c7dc8fc51f7a3f047b581b70b7a031c1bb8523009244d43c487810ea6004c27482a10f3a151418791cb1efd03d6065835f0192006c0d78439073e4f92077c0c9008603e2065c043003603240d787c28193006c021802701de033c93d87bd06110116022846681833e34039404586e60324060801b05360a7c148830305fa011402181af06be007423f8dd501ea12840858195019602bc3308acf00560a9c00d868f0d1610fc2c18bd281930c0c40e80c11baa138a060c29b008a032418180c106ce1212060c1af02c604d440e827106ce2b1a022c04301b606bc169801d095e119c17e830305220a6c00d804501de1d74030881d01822b3c41283690ac647cc34a93d30c9202fc02a8b47168a2ce42eb81250ffe19ba060c04506be010c23380ef06d60c0c14d801b0eba11fc22c84570216056414f829101b60304368800124c2132c44286891a0e2a0c3cb815081830c0c40e82fd095e06bc1af82d30182158c349904907be01540458b45167247cc5a385d7024a4f4c3ff86490fed049638587eb024a2ec430089a88183007406083e5011219d2060c1fd099a03040458a83266d03061dd8bd280c30d745a14045808a119c148804301ea032c03080c086bb1b1c5a240c1968e463c06041c9932226ac19c89a4818329545848339159d018623382fd060606bc1af804301ea065405780450cca1344280865d06b9011602180c908ce098c17e8303053e0a6c2f7801b052206bc1af80b70f0a4c4c46f8dd501ea042c0608195017607243308e111f5a3a3c7b48f7d06f600cc022806083930d7c0d780bb0cc21f9c0e485150c4e2b3a0e4c0b7039209ac56747e7863a2b3a2f7d4ff08fe06bc1af80b721763ebc28a80f503ee06540f08ff3039202ec72744e3839a09c45674467835e) (ReplayFast.packedGroup 6 0x74032800f0022006c34380b1284611bc0a8857b0265021e00e8065000623ec1af83730092003c00d80bd0176019c119867b0d0e021c01780d30952028405883af08dd02c60248517003602ec42d40a18b8217941298308810f007400188fb00920d7c11986870a2e028404383e30b120ef423740a1803a000c47d804906be02ec008851706e6022c06483b3073e18e423240118092000c47d835f017a02ec00e80a10a2e0ed42e38010814302f400188fb06be012493281f1004e105400e845914ca006c1b980bb00ca019c05082bb027601e40588209019a539c473818e819b012447d91f3082a02f41af926503e2210c8ef855700360f8c26885830971028605e88fb06be49940f880fd0aae47cc20a820326be02ec00e82ab0d2a25a4a1d84e313762d342c58b690d5a067c1f184f9025e2d8c0be82e88093000c0328067019a4e9c27481cd03a2218414784590a12098c0508a65009210541f28998809302dc0d883931e76428482a8ff120423b3c1bb80490186180a0d9c5ad0ad906c60ca81b11d763a047578edf1dd23bb406185bd0a9a0c441bb88bc8363052c7ac8f551e2e3c7c7a58f270cd614941ed83770e3106563548f56814302840aac415021b0df437d40a1803a0f948388bd3070a0e7c83883e5000623ec066886106060e940e0806100aa00740868cb30d8e14d4050410d97b2328461881d903fe47146c340a188c6080439a87ef014230ba066c00311f604340e28415070a41c41f2835f017a02ec0328067003a2f4c0aa83a5056a01e40668a1713822a8a0aac10d003a23ec0e2841520e20f945e9838506be02f405d80671236070c00e891b0e7a329c34b80e11e0d04361cf8003003623ec1af80bd01760194033810d083218e4180847916d6138c068815504b104361cf800311f60d7c05e80bb00ce11fc04d8065021a078422c8a6502532704567410d873e000c47d837306be02f405d8065074a0654094810d070904a602a801d16c22e9c5648ba9138a04a45d1419580060e941cf88fb06e60d7c05e80bb00ca0f94086c41508fe1cbca66810c81e303c450b417b81a2197c0aac80910dd050e1f2838516ea2d5c0ec8ac8826323ec084c35f017a02ec1fb40cd86be002c3af409d89be07f204dc00b142d01e600d898d0aa6202436c898680ef138c5b54037838a18b2008d38f076a0a4c145400f9126475435e87128007000c030907c800704240308fe700c23afc0988061209e000c9af810900c20e2c00784151f3200ec02481b306ee421c3cc907f00fa06c43c486eb0e56050c009400f80064d7c03080bd0176019403380b70716006c0078f7b1ac2406c809822303b609b40f78155006e027403a814b005e065478d400f80064d7c0848061016e0e2c00783cb20ee3e5c28e850f03b60554386400f843a0c4409880bd02f60c8c5c2400380c2000c75f400d8a9a4494983400380c2000c0988109071609d43c3800d2111000e084813100ce0e2c03280bb017a01840e381bd013601d4017924d00ee01e4008800f000603dc84490871fce06fc0668f990f32119a066d04f017a02ec07680d3210216fc0ca90870a4a142c6be81bd003a0c644e588610f0e2de41878809231e4724131908b01fe0acc2f88bc714ca15242a38669033e309204dcb11003a02dc0df80cd0136107437c40cd81da06f458880391e5e06540668ba6838f42248279015210e1b143e28737256a41b20dfd0890b5a421a0dacb1104ea2e92098c061017a02ec0328067026206fc20b8131021201840328067071606d40e341bf837e4b6c04484da838f06fc05e80bb016e03b4068802f011241c41f281c71d923b047658ea30f3e3b0a0e3c01d2112421c2d68ba7045232320dac10900c24d7c3cc839f017a04c403080ed00ce06fc03280bb01a200bc0f8801d036a4d343d3858b0a2e26c400e8b2f08c603f405e80bb16561cb4a6381d529b62c3a0dac39f0262019c0df8065017602f407680d1005e022400e83e3036a11e42a981c70b8e145c48092b2838f1bcc47d41b5817a018400e8b3911f6462c5c48b47168a175c84541318212018409881b526be3afc3cc80b7210e3e64a289014836b018475f806102624d7c35d813107160184084935f038e06d47f38f9903b700ec0f7837e838f018484341b580c2421c0aac06126be3e640848fe703de018483e935f071605543c4872b00c206d429881c71f3106d600e8ad082ab00749c0840315a104c60308b11021201841c581551522076c80d8feb1d92423c84e9077036a0ddc293854d26a2427c098866b0a221f1489186db0b7644d4849844d0861076e0308a91071602dc0ed8eab1d96142c2d687c7260d076e0ed80612029076e0308a91016e42241c5854d0efd05560338065017602f40aa8263037e03b4068817b03b6062440485fb26f209e20edc263064e4de407c827882f71a84336415580c202f405d806500ce06fc05b817b01a200bc05b8c4d00ea15040aa417b9ab6350c6c48d13145635820aad09d1d9600dc7d14131a2ba445484f4109a54202f4032801d021208ec15a934703e20adc1ba91d5058a0b1c35084f528760d92084c1e9021204c40aa83eb07ca22041cf415580c204c45488b11174904c600e80bd0be904b64049178821301940f04105972e0542030c2d311f61a7447d82d3017a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc63e80551082069c031812d23a61c2c3bb864f1929018e0318c9080ff0074000840100fe02649f2812d08fa02aa096c8410b7211b403140aba12e3b147cf908d071e2e6448a821924ca406204cc1af06be00049b6935f283a4f9427689ac80ff0074000807f108a0c0c17e93e5090645bc94f809904e24d7ca0e82cd091d026624d80ab200d01fe1af801d00022104131809910c2008c09b80db01c21bc403f83730c5211f46478805072e114203fc099003a0004200813701b61bc43a1884101c24f9401183c9198a196410680db04c6218400e80b7189a3be4625886923aa097c46e813b025a01fa09dc27303863ae4a28900e826f000404c93e504c6218405d813702761bc479a8f031e6239f4106838f1e3608645cc413b84c606bc1af83f6826f098c0988099003a000420093e504c6218405d81af108210ec09b83410fe204ec2dc830501ce11cc0b9409984c606bc1af8001003a211c1a480bb10c24f943908137027a109c04c81c306963c1209ec26310c202ec09dc6d504c606bc1af801d0d3a1fc410484510c721fca09bc48322de3d74138849a82672124663408581da471c93282b711f6021415f83b8825f15ac7e0412d9f420e3c7cd410580020e8a07cc01d02f20842078c05300e1036602392d30711034e2d084e081a3418c87882771ea90336292877c8163006c16040a18172174a04ed04b1df608647eb409b8c1a10a2049c96708123032045c16514c9021e2bf86c90e4d01e602d845480ef4db408c406580ca019e47d8db1047901960339155003a06ac032917707d60f5c00093e5041a07145d2406580ce06ac0b1813900024f9401f8077075e0194a6d858a80ef00043db86a50b0a307a032c067209a00fc0009391035645dc9c582c902c604e40c693e5075e312c2e782dd00c9019e00d815902b6019c03b800100464f94076843880ef08fc48f4067803a03b448f4065a09a01941cf904d007e01bc038939109f604dc09c938b23421ed42274065807e0194011806f00e24cc4242847d01f213ec23085e7284101968aa8001235200241318065089a11fc8d588fa80cb0e2c843906d20fa3e647f38ebf226a088c394938c80c3172c5e14005800a470c9554049974a256c2028bae805f0fe42ad83fa8023437487984411ead002e3ca8798800700741244001817a000c47d835f0092007400580bb00023be48ea8373074a019c032801b0b16004404e87f5060220ba008c6b30aa2169c94b82528017004400188fb00020e94005804900360dcc1af80bd01760194033801d057a04b401780770d665334129802700c2130c31492970f4d018600080bb0006006c03380650092002c008802f00ee1acc05e94cd04a6009c2c888fb074a0d7c15e869708b20c049af856300c2007427182d10fea30740a083df085e539c1cf83bb08c601e46078aeb182617fc37a40798e1e11ac21040778cfe4d7c05e88fb01760e941af82bd0d2e006c1b9801d013a1a9c37684e305861854471860f030e22e409e83d9060e01dc387864280ef301c5758169094900be05e800311f602ec0008049074a0d7c15e801100ce1a5c180935f06e61a2ca6c8655013a0fc4271927b04f611fc0a84011800623ec0008301074a012400d837306be02f405d806500ce0074007851704660b642fc8465252e0282000c04926be000c00d88fb06e60d7c05e80bb00ca019c00e801100f200bc18180f100020aac5c4868708fe0412000c01d01a205ec4378001101221a4212402f80924d7c005800311f601940f08067017602f41af801100f209ac1b9801d07161a5c18484590c2e0514017886901a622e4271807715d62f2c0ec8bec80ef1c3c8eb94bf180a291404994ca805f007400188fb06be006c0248309028a019c03280bb017a1a5c22c800b26be004403c81e1025a0964271802f0c6601dc2c1824529b213143238c110e1e2bc203bc7a70a5a22e453c809523ae1914767402f87060da2008c0030022128c18440118006019c05d80bd11f6004422c806503c2002c024935f00360d7c04380cd04d6026c15580d1005e203403b84d10056146c153858f250a0f740ec8bde80ef000c47d804926be0dcc1af80bd01760194033808b000201da04dc00311f60c0c024801b06e60d7c00e851717121dcc2bd8624810f000c47d830300ce02ec05e801108b2002c024935f00360dcc1af8065003a4ba43d3858b000201dc15586950a2e4b84064802b0956036203bc01b01a209848dc8809031e239c0c3401186be026a005c003003623ec1af80bd01760194033801100ee0e9450b800b01e101de47d835f017a1c42008c04926be000c47d837306be0074008808700ee13dc43491d50162022e000890480ef021c008804926be000c00d88fb06be02f405d806500ce022c0968077074a1094155407780924d7c00188fb06be0dcc05d80bd00ca021c033801100ed022e0438011003a000c47d804926be0dcc1af80bd01760194033858b011601de03b80d38036034412f809d101247e2058c8fb159e0d7c05e80bb16d62ecc27184d50e1d022e0438011000623ec024935f00360d7c05e80bb00ca019c1d282ab01a210940178809030e022c43783df1086107c5d94087800623ec024837306be145c04383030ee622b4024935f000623ec1af808706e6145c3b989050606) (ReplayFast.packedGroup 6 0x14640ab8579003a014c03c813d015a095c2c083450b6a03b42d985c9038e072431d8811018e19241f081a2839300740298480838f23d422d81c680f304f4056825702ae0074029858100aa529c0ea8079039102b60ab801d00a604f402a80ad03b752a4a538811043a0e6c77441d580ba017c1e08810815b055c00e80530b0202b440880c706a205c698b8b2681f701540b880fb017225d2056c0ad02ae06e428c86e9003a014c39383290f8212040e3d16f214d02b60ab80ad0471068e169893712f6071c25781a312da07361818480838f107c4ba4157847a01540a840c7a58224da05dc0530281022620c808901760a6c7ab40bb818e02ec029815191f6053e1b89153008902ee063829b029e00a414d80c71bfe0a6c7aa829b027a0a3c06388b1029e3cec6958151053604f406388b11e7611dc05c81f512ae087405d414f85360a3c0638519027a22c414e8f590372055c0a781c705fa08f48c380310b5208d46ff8811039a0754742821d1e4507567408247043a07d478841cd9cfe3d1c0508f14838f248c6378f3a829f00740a7819f28c212b47a341578292055c0dec8fb033f0dc48a9807e82af05fc6ef8e7f02a339ec73c8311028105268d692f309750506943896a818f022414d935f1ead022614d8e8102a2118c0de8157053a0a6c7ac81490cd605042b1828f04c63c9c7aa83db033e02240e384af1e9614442d684e70f961f442ef86190c3a178c3e281b71a6a34c41bb85232246151c2a487b90f42112c0639354838f0fac0b2868f12062a920a8c29b1eaa0a6c14e856302923d6433581c71ea20a3c79381bd02ae050413181510fba1f7c39b879b0f924ad478f8561011216b427383c927724d147a787fb1215071e0b2868f0886240c55641bfa68a25a410941bd853a0a6c7ac828f0b7a3c9a0abc29b053a3d640a4866b028214447408f4d02ae1d3a0cfcf271e3e05ee33585110a9a077c3e281558e6e1d342de820a82930a6c79d414185363cec14d82291d0102ee14d8f1111f602b617e823480ff02b405d801d00fd048e23881ec81772e64056c045017605541f240a3857e237a031c15d0ebd011600e80b7020a028c0228ef900c61dc2022c0a3020a003c02291cf06062c8c2428398808b04ec056800f234645e40228341014604140de833302460c74555839b1645048e0518105003a01fc56340a3801e028a05fc10116d5028e08281af017e00740a08ef923820114014813b1cae028c0de812329820a845cf834f14c9028e0568105035e02fc00e81411df2395c8e080a3008a00a48d183c90276158c8e7828f0a320c0c17e83210b0e0d140d3855501ee03ec1f1890f095e32644238b9907a21b040a48c53033e320c2fe8803040a1c6c5e6414182f60504a538045005204140de81fb069230020bdc141294e011408291cf274e0c0c4368c8e8283395c0828b990276468c8bc80450052041400e88470672314a05dc01d080102b600e8105080101160e68045020a04ec1b9801d06be06f40bd8265017602b472b81412382078ca6681be837b0bf4082800f027606bc1af91a311be395c0de8b22837f1a9c77c41bd803a0504091807e83631d043ab8806834f270c4ea8a191446266c40b8a00831f37843118e1c831b529c19f8289116105f65b0834f175505ee060858482e711bc00e804881d3030c2de80e88137141404d410ba74e042a0b4c0012091056e275826682b3098c1c8415382a623820a8c50d0961026e27b809a829f007409d878b235a161a0a2c4f114ca135c49e4083878a020c1df4141a98212245cc413d8a8a461a09dc6050aae04de00093e68267053c2e88ec702963cca096c27f0f26120a093c00100dd046ea6d88fa8203003c057800127ca487429d400f8002007420088fb27ca026408d8b9916460404932800f009e05a442a400f91f600049f2801d0802026408d8b9902024994007885482433a6c7c3821d1555018e2a885a6801f018c000806f007e23ec9f2801d0802026408d8b9902024994591837301da05a40e1800f253e386c422411b803a000420088fb01324f9403f810124ca202a080cbe507c901fe9f98bbe80c707a4031807f249202ae000848480ff000400e83d10802210402a93e500fe026494f80ab09b20b9c70c40ab88022e6459182fb0a06046c9328fe7015614d461581d917a902ae1ae8fa080ff00741e8884118fa1ebc61981a706de1ddc385807f01fe11c4093407f89b230a2031c07f000204dc203801d108231f417c83d105d6211446882d3025a0bd4055884700c6040405b8055027604cc8e887770e16048406f813d009e53343b8413d8c160b2c1218251062e316a09dc07f000204dc00e8841027631f209bc001026e01fc09e8483071904f6169869c826f000400e884100fe0b4c09b82fb0d3a0f4209bc001164502ae03f8001003a2104055813d18fa04dc591413d803a0004055807f108204ee17a8b228157000400e813b015631f209dc01d0002100403f82d3108202dc66293e5013204dc567877128b2517ca188b5b052904de17782fb108a46ac1e840ab80020074420807f05ea52e400e8b4280ff015400e80011082018c03f8c7d0156069c23691d30e161ddc3278055003a0004420806300fe31f405581a708da474c38587770e121e8c0808cc3220a114a055c001003a)) (q (ReplayFast.packedGroup 6 0x9c27e83c480eb148c1bb80d9071201d43c0884f0789013602682630112006400682290cd6027c0a580ab01310136006801900060a742ee809f0112004c002829b04c60b4c026844923ae3b9c0538ee106f2152c050859501570c3c95e40a18a463b7a026c66b0b7a00d406181b701de03a42f1890702221f743ef8d1f1a361d343e4872304ee0c5419c804d1dc6029c77083790a9615b43d985ab0b26148429292d8809b1e6c2de81b706f605bc2118487268a3b842a5856d0f6616ac2c98525094d0066001829d21e600640068013000a000c14e848d1dda08a4249401980060a7405b800d0112004c04f8005006a43c4776814b0452115c81f85a5091a0974564400d801a0a74857400d803242ac1318089013e004c7678003009a02ac2de803501860e4c2d680a11fe2003485040ab800642b200cd4a10027000c00c8e630032393404f80050032000c04482630156004c288866b1bd6052c114803906a611247198e5f014e079c0148e58807300e40a580ee81570a7400c8e650032022472d87071bd5029e2489344813f0a3c0019065051e0a748338005003202248318e3b20aa16b404f905f079a00a475d409fa0aa06fc808821f0a9a15b43e686ff0f5a3aea04dd42b1fdd026698a8276805308a42a5807d22ba481c04f400580320e8c0024013853a0064732400580320a740028e650026001414e90f080270a740018013000a0e6c87985ad01320a6c00c8029000a000c14e90f3215e3bb411480b912ad026654e801d018d0016131829b01120064009809901360a3c82a8005015a029c2d680ab016500162868447022e0012055d4a7214e4b2c05540b38032529c0098a9d1d9e007405c8936815700a405588fa8137029c33580ad0132004c00c8003053a0a6c1cd809b154200a40b840ad814e026400c800301120a3c7268e3b0cd616b405687c50e9a09dc1878311279638ca056c3c909ce08a46f540a781120a3c001906501860064731803501320e6c85680a70026098c05680eb0e061d3413b833b172902b600c80031cc602641cd80a7215a19940098089088e175c0568a9f060631ba056c0030032398c1cd829b005202ac120839b21ca03b40b68c9705fe18ec06984950e9207d47ff40ab860625e2053c09900260064001829d0536398c1cd809b154200a44bd80b91dd5026e34c8a9a8133000c87780191cc203dc00983c901120a3c14e829b04c60b4c04c844721563ba483185bd0cd636f42888229267e1bdc37e87010e9a1f443e780d10e46177c8ae84e7062a1804363862b0a8e4e1a04cc089006a1444009828f04c6418c077866b215501e606185e080270a7404c8eed01320a3c75d80991d9e000c14d819501323b3c00980030792098c75385a506fa01e2009c0191bd6000c14d819501123ba41e4852503ea19ac2d691190f761efc3a687c904ee0ce4273400d8b5a06dc1bb80470a461694810854d001a1c7c2f8820700250266001829d0bba0f2400c8089051e00e40a594a71c9a415485690af215606dc2de85ad01423fc485085230b4a1bec8108377001901e60bd8eae809b1444856404ba19240c41528ede804b052c01c80c30b7a0c448ad80ea800b187c0024019804a23ec18180ab0032009447d835f06e60dc4231804103a213b41d2805500060b4c0348179000e04ac025804d12c208f2026c0b3070a2dd45d089c512b20d6c26e80a701fe069491e404b847a03e40864025808207442768025026e0e7c0384025804a23ec1818003091e01161cf8470804b07041cf8071071a0092010c00100d1006602081d109da000c0e080190042011400088fb06be01a40bc804b009a0dc40c3807924e60f1a03cc1c1003200840228001047901160388025874a2dcc563805505a600745cd88fb0606126c5ce8b55040206c43994021808207442778003071601bc010804d004a23ec1f283eb01320e341af84a109320734683843319e100961c5807080330064000804103a213b4001829d051e0a6c0dc88fb02f2208c0129459042a206c4b4851514124dec26883e8804b000c086401980820744276800300e204dc086400380060224147829d230e4d7c09e803102a2014c00c8e4d1c6637ac03d821d14ca34ac012833f0b5e0c4413b89550ea2103c9644025843a2dfc1888e3a80330224001935f1c9a052c6f54003853614640018025230e005c03c815d008a014c00c858b1bb613ca00cc045047a000c14d81650d0a19fc28c8025230e005c03c8ab5003200540c2804500a6015414e81b90aee395c37185b31126184c3c9827f086a11ec8b788670b8901e62aa842b09921632012c29b0006011428c829d037204f48c3801500320594263818500a6015411e85790b6616d435a8079294e009447d80fb060621b458f4025905a06140298893004a071a03cc05311f60c0c242881108e240dc10e8ee4808b000c02a829b0051000e04d8053003a01e428c81b90f4e000c02288fa8137026c09e8055015a00740ed40ad80aa06f411e409b813601540de409b847a04f403c8519051e06e400e814902fe3b3c0a088110672031a03cc13d015a095c0ab801d00a6160403c83450af21464044828f053a06e42d985b501da17240d1864104fe0bdc04d8811018e02ec07e83ab0c9231440d383e1022625cc1ac895e834706e414d829d0ac6) (ReplayFast.packedGroup 6 0x1c8228ef51f9a01ec20683c9018a03c487e40d98a7601fc057921d27ca067a060c49507fd01765558121042e088c75b404385fa006c0d780430332030433c80d880b701744da805b0965017602c805d1439022e06d84af029a022a089c00f082501be11284b680430084037410f80824694027812681e3043c07880011731043e1c5810e8223001c567410f883212141c640d780a603cc47d40919f663df47d48fab01ae3842047c08f0122299206ac0d5114d04369eb80731e5d041e5c88539175100ce019850b07361572002c971000a10fc4d84047808e1fb478682191e4901b629c806c81f714dc62f87e481f3086c0e5406180c22eca079c001029d03b61f3930681d30104166806881af1f8c1f780f30f05035606a80d71335039e2d9871481c719f4341832e81c3127407440df893e427a06ec1f31ef1035e06f80e313c1035606f80e114dd031e5728b2706862c32049c63f10fe182c3aa40839bea37841128de880cb024c60040458526037446a40378e260792008c083002219ec3408037065e011434381650a2e06ac3b980c7061a01943ba40c781820dd2041c67b006e027c11e40458d0e3e3433d8037013e05a411e4037808a00dc11e40458d0e020c35981ab02c601142bd8d0716a60f8a022c68702ca04ec04191a1209a011401b86b3003619ec00880c708ba03ec1b394b6818f03248aa868708fe0da41e98ba48107170400d8687156a44346e0861123220592022c4630022011201bc5c10036145c2bb827f003615dc2c085170cf61a1c008847f006e006c55a869b033a060c42d4037803a020c62f839f09e500462f580110cf6006c01b85770f26027a01bc011003619ec34385e50bd617b43668037014e0cbc07c853f198a0e8430388210aea370490480d5156a2e0c06b80e7018e47fc854824f03363efa073c287097e442483682d5186e10dc85240d7a1c20a1c88490a6818f2304222832b01da41b201bc01100361a1c2f585ed0ef208f40d593a3252200dc09c83ae8103006c3744037802e4eba008c01124c217b49048657006e1cc44009459119d00de28a80118022331447d40118bda17ac0e780370c72006c41288fb00221ab43bc877b02e5004647d81ad0bda17ac0e78639104a18c43669143065e19f432981651f1a035c96f8801018e00440f691cd27d500de0738653020e17ac2f688fb035a05dc04081cf006d039e083801b0bca17ac2f680a70ef21ba447d86cd02ee1d5407381cf047a5124316807f00024022083c6390c621b348a185e5020d04266478ca7081e2612081d4c102030d1c9d840998c1218d404c846081ff02cca188bd1171103f63438bd1021d03ee28b80a10d0203e2076c0ed13f20b544f240ed85d60b7c5f640bf84ea04cc53240478fda08841138f0080171e64005812e800f02fc038805302f223ec02382fd0606000c003837301da03ec11e85b712c216441c28143138a2ea45ba895916ae189c3d840fb82f208f443985b70b3a4a7c03589c114c903b605f807100a605e447d804700060dcc0e294590b6e08f205fc8fb008e00043d4404791f6011c000807f27ca02bc90e880f10c2001c08080bf0ed24f543f983950e1e2eca023c8fb06e601c4029804710e608f2051c0ed0145034e07680d2816303b405840f981da059a07bc0ed026903be07683a681d703b41c040e981da11a2072c0ed0d21018e076806281bb03b418d40d981da0daa068c0ed027d02060768080818f03b41fb40c381da056205dc0ed02a502e60768624816b03b447040b381da141a056c0ed0e3902ae0768192814f03b431b40a181da170a04fc0ed0dc5026607686b8811303b42e6407d81da1382024c0ed0561011e07688fb06e2011c1708179016a061c024830129c10126076882300e223ec1b8830908f221ba023c07100a605e447d837300920f1c1f284ed0ab2158402385b7038a065a024c31f0b6e51644308048800f23ec00381090011001e47d8303090a03b41488003007e00040bc800700a6062c3c2919b07d6168c1fd855f00930714024407981da232a03acd6500060dd202fc401003a13ca025c04b00e63cea026c14700e6012c2b985f71eb1012e0a3804b144a24344f1404b81ba037c60340478006457a017c415005d00e61178b2c806b086c9834029823608f2013c00100a5009601280271f6e089c8604027844608a47ec40259d3e4d0477e40198006473a009c04f272600048d340118fe20782003c8fb06e2001a006c00310c100164b8805d00be24b2001c09f003216f40068089002600d406181b7000a000c14e82630bba009c775814b21de004401280eb207a1c0c36d90c906ee011c2919111261a1ecc1f683a90ae2434a008c003004e0224002809f0026003400c829d053643241318eeb115e0044014844121de01e46e48dc5029600d406181b706ee011c06c86e50dba1b843a887810e0a1c8c13b911101ca20ac081831307e6044c38b402984fa01f405390d2804f003400c866b00060a742ee809f000a022414d8263004e3ba40a5822900720d4c01487a5109a40ec05390d0804f003400c8003053a177404f8013000a0224131804d004e3abc1b0854d02aa1f140d940278cd600d4061814b04521c1c01c8353089240d481c8027206600a61ea8028804f16f40db8491009601d4226842f085a))) (q (q (ReplayFast.packedGroup 6 0x16841ff8183003219b203ec07d00f10246005811880fb0404429407b803a00643d5407990663262034c0d51e75009e176802680c345bc2419082807f1b5c0514021807e07dc010405b80b22b22018c28d157d00be0b280be8057007c00b80208053000c18640278cee420a011ce8f01863b6200cc0d7004e01e4014807b00620ec4011807107be160400c802f00b61054015405b80b6106a017c019005e0c72018c02300e201e401483df00f615fc2bc801900361d240188485025a18e436985b3013e018421e8095191d018605d849d270900c6011807900f6160401480710732326401383df0afe15e400d82d30ac616d42d9803111ea029c2ea80a10c9219cc181829f02be4ec40b2887d06ad00c600c8471082a0da2013c079005201ec0118853159e0ec41ef85810032008c03885b5004e01440184027804601c42bf801b0af2168444883b107be160400c912900620ae41ff8027238100c60308528805301ec62f88fb0046006403c83c900f6160403e80ab193202b4014806910a60dc4181803103c61594358406990a60194034834d012102b601180ad0e92006424280b0815b008c03c807b0b0202ac64c874910a601f400c80ad0606040a056c02300f201ec2c080ab19321d24429807d003201941a694c08157008c3a4885300fa00642f9802909fe53041118e1280fb008c038407b804608f203cc02302ea16d4011807925e605d402f80ad003201ec03e807108fa0e643eb407d8032008c0ba805f015a01e498292f300f6006c03e80ab1b82524c058c071024502ae00c802300e20e641e78c8480fb0064011817500be02b403c81090b4201c4066933101a6010c0708497087901ee2d091c107fd01e6011817500be168400d85770afa01e423180ab08e101e6011817500be1684056801900f23b6c03d807d016211f40f6407d8ade104203dc57d0aee1b3c00d8655013e22441c3807d0f2601ec0f6881506e2075a03cc02302ea017c2d086cf0afa15dc0568019003600540598655013e0e1c03c879308f601c40f640b3802e10ac02140ad818a0074269405183c2014406040a5820e2b22051d4590b6d027627684fd0aaa26ca04cc07d08fa121404c887e812b0e2c04a80711cad025600e8e57071602dc0898e571a0e1a9405e866c81171a942c24023804623ea044c2e71025021e1cf800b074502164308835023102061b988fa80f71ebc185908280d31d2403281c310a5019e0d4897680bb166c11a40538ede3fba019cfe520ee38fc0199078807b039c7f7402381e6008a01ac513006900c60c480a28053155c042402789ee056a005c8fb004e002c038869d090a002e9af800b000205e4411802900620ab4029805d0d421ab443f934b03420b5c932803c80bb002c014803100a64d7c15682790002208c02e85330dde150c13480b518220abc578405d801600a4018805326be0ab4000882302f208f416b86d70b6636c493281a10079014e9af800102f21bcc11e8db124ca09e41568c1d16d601743108a791e5e0f2c0a58ebe809f150c065403d85521aec0864031800200c2014c001005200c601f806900ce07da014c001047a4d7c005803d005200040bc9265071616a48ea851f04f20ab40188b6a807b002c9af8279055a2bc2018c6b71eb2027469e80311f8900a606f809503f20372008cf2f002207e40f98efe80233c2c0f58f188017145c00580ff0022009e47d80270027008c03840118052002e01e801d002601c49af80530016004428b858d0aaa03ea01ec01b0026145c2c085790b6a16cc04480870e4e1e4c61640138102004a018c1f925ae12f2009c01306aa145c01885550b0e0074045807080630f8c0664013809e008400b926500620d54009810f03761a1c07780a107be098c20880ad0b5200742da857900e2014c07b881f0716185c28f803d1f82043c009804f004200c400b92650d0e06ec07783c907be0284131841106aa02b42d4801d00e2014c2da80f70af20e2c30b881f0a3e00f47488f7f1f723eec03d854f07de0eb43c686df014a139201ec0c9007a47f2056c68710d202cc07e40a5837603bc1ef84110d0e0284131804f0042005c9328013021e145c00382a31072171c30b86350c5e02942d4801d0e4e01c428f838b015a03642358fb901723eea06cc03d0193017486890c701730fbc5d7403d83f2143c35d803c815b3e9c3c890aa8117004c0b280010f0e05e493280ad1e763b3c08f808a815b11ac4838a648117022c85440818cf6013c3408036802302b4242801b015a19ec00886810d0e145c00080530f0e002c0a28ecf01b217a404080c91366173c2054081803615dc04080b881b3145c90b85f90666171ca1d40ad803618e4317836d0159033600d851725e616340759310818b0a0c591402d805a12d204ac78f1fad023e047895d012a24ea025c04b1545030e0668ea4817302e423f40838106063c11382231ca902de01188fa801f341c00740afa99a16da03fc83b194d010e0ba8c5f09e500b690981d3239e05aa011c023000621840cf4023833e00b420c802300fe02bc1b980d9035e2dac05b8305008502de06c8111033d010e20c87f10262114446a80c2805b01fc057819f27ca487401180d9003a126c4e380b705fa010c0168b6b090642dc7e682851eb902de4e3801d093602dc1848263159e) (ReplayFast.packedGroup 6 0x2c2002c3a30003001c002800106161b5c004804300e100260028009090a0122000c3a5000100260028470800f00140504001800e010c36b8005001200041868829001d001e0008007001602740188f7509fe53041148070801f0bb403040018026000400c8007001e001c004800500861b5c1868f8b0bde445c0134013800a17dc017800300161b3c03c80b5003e13140584001805e002400280030572000400980ab00ca027417885f7016a13142b480608027001400185a10b2e17da000c00100b60192000c0070032016c000400f80ca0006002800b0156000403885d90049001e01780310006002c90a81cf0e72359400c84ed002e003c36b803f00860194373806b031a001a007c085000a00a2004c0090062004c00283090006003c0288495013a02cc2cb853d0dae00041a180a2801f004c00283090006002c704809d0b42010c2cb86d713de0054063800e802b3904836839b1f4217dc1404013800a0c240328051006238245784009800a0c2401881d30231001611c80050da6010c0098301060600740058065013a0004038834d0059001e1a28032800b08e407a86d3000a04640238092800b03d405480050da6000c005802f07d60f9423e87e90ea90016369804301ea00ea001c00300ce08e2001c32d002a002c1c28a27007208e400e8cb500060024726800d00b200dc0038ac8800708e40048371003a00145518a270016008c5d2833b008a015401e800305fa071425a806301ca2c1c28084cc807b00f45734045801208e40118ba5006e000c6044023869a2e92002c239000a051c004801d0606012c0be83510696302a002c069144e0024022805911f600740028023009a000c17e803717562d5c5d48ac916ea1b0400380890c02076472686670e9500de0058083038a00ac01f4023871600745138037009a0154004801d028e002c2d4826300060bf40e284b5056e014c0538b3300ae0d44011405980122e94024c00b104a123c0019212808b017c47d8a270012007402d804919462ca45d0800700b20d447264005801200740058031000a39340228df3014a0d2c04183510006302a022c009006200147268371003a1b5c0a38a2705a6002c0538045013e052c29c806d1cea01d403780ae80bf23ec00e805b0092328c5d0808d06a23b52023c235010a0a5c3b54009802a002c1c2805b011601dc004809705f6289a004c05f00b6002c048807d0746289c015800900fe0214a2c86cb02e60fd4023407780be0e8c02a803480bf005403b841100bd01de0188118802b016c0b9808f00b6247400a8017003e0744275802b0006079408c4015811e016c48e83c309ea13b40e880150006079403b408f8016016c2b881c48077382404e4035812a00d404d81b4806b026c1e490891d7e0f9401a8415202900d67cc803b210e16b41258035011e03e43e2873722ea0cd483640959c824d7c84480ad202a01040e88739257e421c284908b0b5a02dc365809500b6024404c9307159e2f040b987c50a5e0fac1f28125210223ec00e8ad6816f4d7c84490870b5a02b480a8bbf043e41b2050c4850141019e36b8066807b016401e4085810a017205ac00b04a902ce00585b68163002c331408f844203b2022c08f15462ea404680448137002c02e405b8016026a01bca2700b600da057ca27194e2ea45d585d7281901e636780ae8003000403c40ad800203a2055c00124c5023e000808e8073000401c406580020192053c0010289028e00093b0814300043d5407f800201fa04fc00102fd02760008748812f000404b408b800214da002c0010009006e00d885680e7000441140718002214a034c00124d90026000800880bb000411e405380022512024c00112f901160008980807b00044b1403792b2000600083a3016e07a408280010ee900c60008070805f002c0b6401d803200f400e80850f0e042c08c85ed052e017200ec019007a3314005801d008a02a401b85ed06c618bc19880730092038c8e5802f038a29949eb8df11e7600c4199833505de26fa01bc0190036002c029803d008a02a466280190d9e002c90b847f011609d40e282d70422472c414801f0cae00da022c03d23160604662801d0036002c0bc82cf1fde00fc024859f0e2a22fc22f8068807b0064005803d274e0dc40e28fef0b3a51242ad8045287100f60058fef294a05b43678873007a05cc26584c514ca01cc9eb8f3b16d60f943318335265a2e12045c8b3021901a616b8c4d021900ce0398068801f00cc75e4001800202dc47d808b001d026e08e88fa807b002c01e409980162a4204ac00b16210246005826e810f002c167407d8016527a03dc00b0389019e005887300bd010e00588728033026c005c08700f602540218581003a002c00c88fb0dae028454d8079003a214c1a8874912ee023450e80591bd1006600c8095008601f46d8806680fb00646d88043003a006400583e30b6602443a485810afe026403e83af002e074429e409980860f8c00e801b008615e42bf812d049a16041d8807d276201e400c85630b6a027c324820f0baa230a048c3ff0322058467080cf0131019e2c0801d0ac612bc1ef84c718be45cc03c93b100fa192c03391f08087017c02192f30b420ffc0c1818b01a20064048404380be168400e80430ade006c04e857d0d9e1954096832e8143)) (q (ReplayFast.packedGroup 2 0x299436b80b300420d54094400180020e8c11c800300160f9420a86d701660d54004859d0b3e001c02d802b00e621dc93b800f002611fc0278091066e01ec0038acf27ae0042009c02b0002021c2ed927b00360454020807a801f0e7c0004009806a0154002400780020e8c365800300160fac263802b0102) (ReplayFast.packedGroup 0 0x5d0002007411c40018472001c0008005001a002c015803f038a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28159 : (runProg 6 (evenMask 217) (s28159,get4 s28159 0) p28159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h99 h104 h106 h112 h116
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R (R Z7361 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R Z996 u24 24),(R Z4992 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z2031 40),(R (R Z5547 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z3025 63),Z6743,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4274 u86 86),(R (R Z7646 u34 34) u98 98),(R u65 Z232 65)⟩,⟨Z1303,(R (R Z5123 u48 48) u112 112),Z1303,Z1303⟩,⟨(R (R Z2292 u76 76) u106 106),Z5753,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3214,(R (R (R Z6891 u34 34) u70 70) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),(R Z4652 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R Z5245 u84 84),Z1427,Z1427⟩,⟨(R u113 Z2536 113),Z5982,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z7038,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4874,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z5354 u86 86),Z1770,Z1770⟩,⟨Z2793,(R (R Z6455 u34 34) u98 98),Z2793,Z2793⟩,⟨Z3644,(R Z7193 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u48 48) u112 112),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u65 Z25 65)⟩,⟨Z1086,(R Z5019 u76 76),Z1086,Z1086⟩,⟨Z2084,Z5599,Z2084,Z2084⟩,⟨Z3086,Z6764,Z3086,Z3086⟩⟩,⟨⟨Z273,Z4384,(R (R (R (R Z7688 u34 34) u94 94) u98 98) u99 99),Z273⟩,⟨Z1334,Z5156,Z1334,Z1334⟩,⟨Z2340,Z5793,Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6917 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z587,(R (R Z4720 u48 48) u112 112),Z587,Z587⟩,⟨(R Z1494 u94 94),(R Z5272 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2596 49),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,Z7077,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R Z4918 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u104 104),(R Z5382 u86 86),(R (R (R Z1866 u98 98) u99 99) u104 104),(R (R (R Z1866 u98 98) u99 99) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6528 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3713,(R Z7235 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R Z7459 u99 99),(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5057 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2146,(R (R Z5648 u48 48) u112 112),Z2146,Z2146⟩,⟨Z3120,(R (R Z6819 u34 34) u98 98),Z3120,Z3120⟩⟩,⟨⟨Z406,Z4466,(R Z7732 u94 94),Z406⟩,⟨Z1376,(R (R Z5195 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2367,(R (R Z5828 u48 48) u112 112),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R (R Z6973 u70 70) u99 99),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4772 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1512,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1512,Z1512⟩,⟨Z2672,Z6184,Z2672,Z2672⟩,⟨Z3536,(R Z7122 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z864,(R (R Z4941 u76 76) u86 86),Z864,Z864⟩,⟨Z1919,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R (R (R Z6559 u34 34) u98 98) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3799,(R (R (R Z7254 u34 34) u98 98) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z164,(R Z4212 u84 84),(R (R Z7593 u34 34) u98 98),Z164⟩,⟨Z1287,(R Z5079 u86 86),Z1287,Z1287⟩,⟨(R Z2241 u99 99),(R (R Z5703 u48 48) u112 112),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3166 127),(R (R (R Z6845 u34 34) u98 98) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z475,Z4568,(R (R Z7759 u34 34) u98 98),Z475⟩,⟨Z1401,(R Z5223 u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5864 u48 48) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R (R (R Z6993 u34 34) u70 70) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u94 94),(R Z4804 u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5331 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6302,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,Z7169,Z3589,Z3589⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4969 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R (R (R Z5490 u48 48) u87 87) u106 106) u112 112),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2989,(R Z6714 u70 70),Z2989,Z2989⟩,⟨Z3847,Z7305,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7392 u116 116),(R u1 Z7 1)⟩,⟨Z1038,(R Z5000 u76 76),Z1038,Z1038⟩,⟨(R u40 Z2037 40),(R (R Z5555 u48 48) u112 112),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3050 127),Z6748,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z7650 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨Z2300,(R (R Z5764 u48 48) u112 112),Z2300,Z2300⟩,⟨(R Z3225 u94 94),(R Z6901 u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4676,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5254 u48 48) u84 84) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2541,(R (R Z5992 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3432,Z7048,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4894 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R (R Z5366 u86 86) u106 106),Z1789,Z1789⟩,⟨(R Z2802 u86 86),(R Z6482 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3651,Z7200,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u76 76),(R Z7440 u94 94),(R u65 Z30 65)⟩,⟨Z1096,(R Z5026 u76 76),Z1096,Z1096⟩,⟨Z2121,(R (R Z5613 u48 48) u112 112),Z2121,Z2121⟩,⟨Z3094,Z6775,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4412,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u15 Z320 15)⟩,⟨Z1338,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1338,Z1338⟩,⟨Z2344,(R Z5800 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z591,(R (R Z4735 u76 76) u86 86),Z591,Z591⟩,⟨Z1499,(R Z5277 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z6104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7102,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4924 u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1887,(R Z5388 u86 86),Z1887,Z1887⟩,⟨Z2859,(R (R Z6538 u34 34) u98 98),Z2859,Z2859⟩,⟨Z3733,(R (R Z7239 u94 94) u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4176 u48 48) u112 112),(R Z7486 u116 116),(R u1 Z104 1)⟩,⟨Z1247,(R Z5061 u84 84),Z1247,Z1247⟩,⟨Z2155,Z5654,Z2155,Z2155⟩,⟨Z3124,Z6827,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R (R (R Z7739 u34 34) u98 98) u99 99),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5199 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2384,Z5835,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4778 u84 84),Z676,Z676⟩,⟨Z1516,(R Z5310 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2705 49),(R Z6192 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,(R Z7127 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z888,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z888,Z888⟩,⟨Z1924,(R Z5422 u87 87),Z1924,Z1924⟩,⟨(R u113 Z2952 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3813,(R Z7269 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4234 u84 84),(R Z7624 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1291,(R (R Z5095 u87 87) u106 106),Z1291,Z1291⟩,⟨Z2246,Z5715,Z2246,Z2246⟩,⟨Z3188,(R Z6854 u99 99),Z3188,Z3188⟩⟩,⟨⟨Z483,Z4580,(R (R (R Z7763 u34 34) u98 98) u116 116),Z483⟩,⟨Z1405,(R Z5227 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R (R Z5871 u48 48) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R (R (R Z6998 u34 34) u70 70) u98 98) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4834 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R Z5335 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2769,(R (R Z6312 u34 34) u98 98),Z2769,Z2769⟩,⟨Z3595,(R Z7177 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z969 u87 87),(R Z4974 u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5510,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2998,(R (R Z6720 u70 70) u94 94),Z2998,Z2998⟩,⟨Z3859,Z7338,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R (R Z7413 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z5008 u48 48) u76 76) u112 112),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u40 Z2046 40),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3061 127),(R Z6753 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z263,(R Z4310 u86 86),Z7665,Z263⟩,⟨Z1317,(R Z5141 u106 106),Z1317,Z1317⟩,⟨Z2326,(R (R Z5775 u48 48) u112 112),Z2326,Z2326⟩,⟨(R Z3229 u94 94),(R (R (R Z6907 u34 34) u70 70) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z567,Z4692,Z567,Z567⟩,⟨Z1452,(R Z5262 u84 84),Z1452,Z1452⟩,⟨(R u49 Z2546 49),(R Z6052 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7053,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4904 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R Z5373 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2806,(R (R (R Z6495 u34 34) u94 94) u98 98),Z2806,Z2806⟩,⟨Z3668,Z7222,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z4098 u76 76),(R (R (R Z7444 u34 34) u98 98) u99 99),Z35⟩,⟨(R Z1151 u24 24),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2133 u106 106),Z5622,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R Z6782 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4426,(R (R Z7703 u94 94) u99 99),(R u79 Z341 79)⟩,⟨Z1343,(R (R Z5183 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2353,(R (R Z5811 u48 48) u112 112),Z2353,Z2353⟩,⟨(R u127 Z3256 127),(R (R Z6937 u70 70) u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4749 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z5283 u84 84),Z1504,Z1504⟩,⟨Z2658,(R (R Z6129 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3506,(R Z7109 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4928 u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,(R (R Z5397 u86 86) u106 106),Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R (R Z6547 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3763,(R Z7244 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4190 u84 84) u86 86),(R Z7575 u116 116),(R u65 Z126 65)⟩,⟨Z1262,(R (R Z5066 u84 84) u106 106),Z1262,Z1262⟩,⟨Z2212,Z5667,Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z6835 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R (R (R Z7745 u34 34) u98 98) u116 116),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5205 u84 84) u86 86),Z1393,Z1393⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R (R (R Z6983 u70 70) u94 94) u99 99),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,(R Z4783 u84 84),Z691,Z691⟩,⟨Z1520,(R (R Z5315 u86 86) u87 87),Z1520,Z1520⟩,⟨(R u113 Z2727 113),Z6212,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,(R (R Z7132 u34 34) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4952 u76 76) u87 87),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1932,(R Z5464 u87 87),Z1932,Z1932⟩,⟨(R u113 Z2958 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3823,Z7286,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4244 u84 84),(R Z7635 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1295,Z5106,Z1295,Z1295⟩,⟨Z2256,Z5724,Z2256,Z2256⟩,⟨Z3199,Z6877,Z3199,Z3199⟩⟩,⟨⟨Z502,(R (R Z4608 u48 48) u112 112),(R (R (R Z7767 u34 34) u98 98) u116 116),Z502⟩,⟨Z1409,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1409,Z1409⟩,⟨(R u113 Z2528 113),Z5903,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,(R (R Z7007 u70 70) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),Z4859,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),(R Z5341 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2777,(R (R Z6410 u34 34) u98 98),Z2777,Z2777⟩,⟨Z3613,Z7183,Z3613,Z3613⟩⟩,⟨⟨Z978,(R Z4978 u76 76),Z978,Z978⟩,⟨(R u40 Z1980 40),Z5519,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3009,(R Z6727 u70 70),Z3009,Z3009⟩,⟨Z3863,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,Z7429,(R u65 Z21 65)⟩,⟨Z1082,(R Z5013 u76 76),Z1082,Z1082⟩,⟨(R u40 Z2053 40),(R (R Z5577 u48 48) u112 112),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3073,Z6760,Z3073,Z3073⟩⟩,⟨⟨Z269,(R (R Z4344 u87 87) u106 106),Z7680,Z269⟩,⟨Z1324,(R Z5150 u106 106),Z1324,Z1324⟩,⟨Z2330,(R (R Z5785 u48 48) u112 112),Z2330,Z2330⟩,⟨(R u63 Z3239 63),(R Z6913 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z581,(R (R Z4710 u48 48) u112 112),Z581,Z581⟩,⟨Z1471,(R Z5267 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2574 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,(R Z7065 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z755 79),(R Z4910 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1836 40),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2815 63),(R Z6512 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3694,(R (R Z7228 u34 34) u98 98),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4116 u76 76),(R (R Z7449 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88)⟩,⟨Z2139,(R Z5636 u106 106),Z2139,Z2139⟩,⟨Z3113,Z6791,Z3113,Z3113⟩⟩,⟨⟨(R u40 Z366 40),Z4450,(R Z7725 u94 94),(R u40 Z366 40)⟩,⟨Z1369,Z5190,Z1369,Z1369⟩,⟨Z2357,Z5816,Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R Z6959 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4760,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1508,Z1508⟩,⟨Z2667,Z6151,Z2667,Z2667⟩,⟨Z3521,Z7117,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4936 u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1911,Z1911⟩,⟨Z2912,(R (R Z6555 u34 34) u98 98),Z2912,Z2912⟩,⟨Z3774,(R (R (R Z7248 u34 34) u98 98) u99 99),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z158,(R Z4204 u84 84),(R (R Z7585 u94 94) u116 116),Z158⟩,⟨Z1282,(R Z5072 u84 84),Z1282,Z1282⟩,⟨Z2225,(R (R Z5683 u48 48) u112 112),Z2225,Z2225⟩,⟨(R u127 Z3162 127),(R (R Z6840 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4540 u48 48) u112 112),(R (R Z7755 u34 34) u98 98),(R u65 Z452 65)⟩,⟨Z1397,(R (R Z5211 u84 84) u87 87),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5857 u48 48) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z4790 u86 86),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5323 u48 48) u86 86) u87 87) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z6232,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R Z7136 u34 34) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R Z4963 u76 76) u87 87),Z922,Z922⟩,⟨(R u40 Z1939 40),(R Z5478 u87 87),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2978,Z6688,Z2978,Z2978⟩,⟨Z3829,Z7292,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4259 u86 86),(R Z7641 u94 94),(R u1 Z199 1)⟩,⟨Z1299,(R (R Z5111 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2276,(R (R Z5739 u48 48) u112 112),Z2276,Z2276⟩,⟨Z3203,(R Z6886 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4634 u48 48) u112 112),Z7807,(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R Z5236 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z5956 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,(R (R Z7034 u70 70) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),Z4866,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2782,(R Z6450 u94 94),Z2782,Z2782⟩,⟨Z3618,Z7187,Z3618,Z3618⟩⟩,⟨⟨Z985,(R (R Z4984 u76 76) u106 106),Z985,Z985⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5535 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z3015 u106 106),Z6733,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3873,(R (R Z7354 u34 34) u98 98),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R (R Z7367 u99 99) u116 116),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z4995 u76 76) u106 106),Z1023,Z1023⟩,⟨(R u40 Z2033 40),Z5548,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3037 63),Z6744,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4276 u86 86),(R (R Z7647 u34 34) u98 98),(R u65 Z233 65)⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5754 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3215,(R Z6896 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,(R Z5247 u84 84),Z1433,Z1433⟩,⟨(R u113 Z2537 113),(R Z5988 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7041,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4879 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,(R (R Z5356 u86 86) u106 106),Z1786,Z1786⟩,⟨Z2796,(R (R Z6456 u34 34) u98 98),Z2796,Z2796⟩,⟨Z3645,Z7197,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4056 u76 76) u84 84),(R (R Z7435 u94 94) u99 99),(R u65 Z26 65)⟩,⟨Z1093,(R Z5020 u76 76),Z1093,Z1093⟩,⟨Z2107,(R (R Z5604 u48 48) u112 112),Z2107,Z2107⟩,⟨Z3087,Z6767,Z3087,Z3087⟩⟩,⟨⟨Z300,Z4400,(R (R (R Z7689 u34 34) u94 94) u98 98),Z300⟩,⟨(R Z1335 u94 94),(R (R Z5161 u48 48) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2341,Z5795,Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z6920 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,Z4726,Z588,Z588⟩,⟨(R Z1495 u94 94),(R (R (R Z5273 u48 48) u84 84) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R Z6080 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7079 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z761 15),(R Z4920 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R Z5383 u86 86) u106 106),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6532 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,Z7236,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,Z7466,(R u65 Z69 65)⟩,⟨Z1235,(R (R Z5058 u84 84) u87 87),Z1235,Z1235⟩,⟨Z2148,(R (R Z5649 u48 48) u112 112),Z2148,Z2148⟩,⟨(R Z3121 u116 116),(R Z6820 u99 99),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R (R (R Z7736 u34 34) u98 98) u99 99),(R u1 Z414 1)⟩,⟨Z1377,(R (R Z5196 u84 84) u86 86),Z1377,Z1377⟩,⟨Z2368,(R (R Z5832 u48 48) u112 112),Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R Z6974 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4774 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1513,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1513,Z1513⟩,⟨Z2673,Z6186,Z2673,Z2673⟩,⟨Z3538,(R Z7123 u94 94),Z3538,Z3538⟩⟩,⟨⟨Z875,(R (R Z4942 u76 76) u86 86),Z875,Z875⟩,⟨Z1920,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R (R (R Z6560 u34 34) u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3800,(R (R Z7255 u34 34) u98 98),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z165,(R Z4216 u84 84),(R (R (R Z7594 u34 34) u98 98) u116 116),Z165⟩,⟨Z1288,(R (R Z5081 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨Z3175,(R (R Z6846 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z478,Z4572,(R (R (R Z7760 u34 34) u98 98) u116 116),Z478⟩,⟨Z1402,(R Z5224 u84 84),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5865 u48 48) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R (R Z6995 u34 34) u70 70) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4817,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5332 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,(R Z6306 u94 94),Z2753,Z2753⟩,⟨Z3591,Z7173,Z3591,Z3591⟩⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z4970 u76 76),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5492 u87 87) u106 106),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2990,(R Z6715 u70 70),Z2990,Z2990⟩,⟨Z3848,(R Z7321 u94 94),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R Z7395 u116 116),(R u1 Z8 1)⟩,⟨Z1048,(R Z5002 u76 76),Z1048,Z1048⟩,⟨(R u40 Z2040 40),Z5558,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),Z6749,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R Z7651 u34 34) u98 98),(R Z244 u70 70)⟩,⟨Z1308,Z5137,Z1308,Z1308⟩,⟨Z2313,Z5765,Z2313,Z2313⟩,⟨(R Z3226 u94 94),(R Z6902 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4678 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5257 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),Z6012,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z7050 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4898 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R Z5367 u86 86),Z1818,Z1818⟩,⟨(R Z2803 u86 86),Z6488,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3661,Z7215,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4084 u76 76),(R (R Z7441 u94 94) u116 116),(R u65 Z31 65)⟩,⟨(R Z1098 u24 24),(R Z5027 u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2122,Z5614,Z2122,Z2122⟩,⟨Z3096,(R Z6776 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z328 79),Z4418,(R (R (R (R Z7694 u34 34) u94 94) u98 98) u116 116),(R u79 Z328 79)⟩,⟨(R Z1339 u94 94),(R Z5176 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2345,(R Z5801 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z6934 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4737 u76 76),Z618,Z618⟩,⟨Z1501,(R (R Z5278 u84 84) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2635 113),Z6123,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7104 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4925 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,(R Z5389 u86 86),Z1893,Z1893⟩,⟨Z2870,(R (R Z6539 u34 34) u98 98),Z2870,Z2870⟩,⟨Z3735,(R Z7240 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4178,(R Z7487 u116 116),(R u65 Z115 65)⟩,⟨Z1248,(R Z5062 u84 84),Z1248,Z1248⟩,⟨(R Z2158 u34 34),(R Z5656 u106 106),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u63 Z3127 63),Z6828,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4496,(R (R (R Z7740 u34 34) u98 98) u99 99),(R u65 Z437 65)⟩,⟨Z1389,(R (R Z5200 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2394,(R (R (R Z5839 u48 48) u106 106) u112 112),Z2394,Z2394⟩,⟨(R u63 Z3273 63),(R Z6980 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z4779 u84 84),Z688,Z688⟩,⟨Z1517,(R Z5312 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2706 49),(R (R Z6194 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R (R (R Z7128 u34 34) u98 98) u99 99),Z3543,Z3543⟩⟩,⟨⟨Z889,(R (R Z4949 u76 76) u86 86),Z889,Z889⟩,⟨(R u40 Z1926 40),(R (R Z5424 u87 87) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2953 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3814,(R Z7280 u116 116),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4238 u48 48) u84 84) u112 112),(R Z7631 u116 116),(R Z189 u76 76)⟩,⟨Z1292,(R Z5100 u87 87),Z1292,Z1292⟩,⟨Z2250,Z5716,Z2250,Z2250⟩,⟨Z3195,Z6874,Z3195,Z3195⟩⟩,⟨⟨Z484,(R Z4596 u106 106),(R (R Z7764 u34 34) u98 98),Z484⟩,⟨Z1406,(R (R Z5228 u84 84) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z5872,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R (R Z6999 u34 34) u70 70) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4839,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1629,Z1629⟩,⟨Z2773,Z6344,Z2773,Z2773⟩,⟨Z3598,(R (R Z7178 u34 34) u98 98),Z3598,Z3598⟩⟩,⟨⟨Z972,(R (R (R Z4975 u48 48) u76 76) u112 112),Z972,Z972⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z5512,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨Z3002,(R (R (R Z6721 u34 34) u70 70) u98 98),Z3002,Z3002⟩,⟨Z3860,(R Z7340 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),(R Z7423 u94 94),(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R Z5010 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2049 40),(R Z5569 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3062 127),(R (R Z6754 u34 34) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z264,(R Z4320 u87 87),(R Z7675 u116 116),Z264⟩,⟨Z1318,(R (R Z5144 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2327,(R (R Z5779 u48 48) u112 112),Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R (R Z6908 u70 70) u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,(R (R Z4694 u48 48) u112 112),Z576,Z576⟩,⟨Z1453,(R Z5263 u84 84),Z1453,Z1453⟩,⟨(R u49 Z2548 49),(R Z6054 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,Z7056,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4905 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R Z5374 u86 86),Z1826,Z1826⟩,⟨(R u63 Z2808 63),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3689,(R Z7224 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u76 76),(R (R Z7445 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z5623,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3107,(R (R Z6783 u34 34) u98 98),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z344 79),Z4432,(R Z7710 u94 94),(R u79 Z344 79)⟩,⟨Z1356,(R (R Z5187 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2354,(R (R Z5812 u48 48) u112 112),Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z6941 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4750 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,(R Z5284 u84 84),Z1505,Z1505⟩,⟨Z2664,(R (R Z6130 u34 34) u98 98),Z2664,Z2664⟩,⟨Z3508,Z7114,Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1901,Z1901⟩,⟨(R u88 Z2889 88),(R (R Z6548 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3765,(R (R Z7245 u94 94) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4192 u84 84) u86 86),Z7577,(R u65 Z128 65)⟩,⟨Z1264,(R Z5067 u84 84),Z1264,Z1264⟩,⟨Z2214,(R (R Z5668 u48 48) u112 112),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R (R Z7746 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5206 u84 84) u86 86),Z1394,Z1394⟩,⟨(R Z2399 u106 106),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3295 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,(R Z4785 u86 86),Z693,Z693⟩,⟨Z1525,(R (R Z5316 u86 86) u87 87),Z1525,Z1525⟩,⟨(R u113 Z2731 113),Z6216,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,(R (R Z7133 u34 34) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4954 u76 76) u87 87),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1933,(R (R (R Z5469 u48 48) u87 87) u112 112),Z1933,Z1933⟩,⟨Z2961,(R Z6584 u99 99),Z2961,Z2961⟩,⟨Z3826,(R Z7287 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4248 u84 84),(R Z7638 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1296,(R Z5108 u106 106),Z1296,Z1296⟩,⟨Z2257,(R (R Z5728 u48 48) u112 112),Z2257,Z2257⟩,⟨Z3200,(R Z6878 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u76 76),Z4620,(R (R Z7768 u34 34) u98 98),(R Z506 u76 76)⟩,⟨Z1410,(R Z5232 u84 84),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R Z5911 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z7027 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4860,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R Z5342 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2778,(R (R Z6412 u34 34) u98 98),Z2778,Z2778⟩,⟨Z3614,Z7184,Z3614,Z3614⟩⟩,⟨⟨Z979,(R Z4980 u76 76),Z979,Z979⟩,⟨(R u40 Z1984 40),(R Z5525 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z3012 u106 106),(R (R Z6728 u70 70) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3864,(R Z7348 u94 94),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R Z7431 u116 116),(R u65 Z22 65)⟩,⟨Z1083,(R (R Z5014 u76 76) u106 106),Z1083,Z1083⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z5581 u48 48) u112 112),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3080,(R Z6761 u116 116),Z3080,Z3080⟩⟩,⟨⟨Z270,(R (R (R Z4354 u48 48) u87 87) u112 112),Z7681,Z270⟩,⟨Z1328,(R (R Z5153 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2331,Z5788,Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R (R Z6914 u70 70) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z583,(R (R Z4712 u48 48) u112 112),Z583,Z583⟩,⟨Z1490,(R Z5268 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2576 113),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3463,Z7070,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z757 79),(R Z4911 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1837 40),(R Z5379 u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2826 63),(R Z6516 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7229 u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u84 84),(R (R (R Z7450 u34 34) u98 98) u116 116),(R u1 Z41 1)⟩,⟨(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88)⟩,⟨Z2140,(R (R Z5639 u48 48) u112 112),Z2140,Z2140⟩,⟨Z3116,(R (R Z6808 u34 34) u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4454 u48 48) u112 112),(R Z7726 u94 94),(R u88 Z385 88)⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨Z2358,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4766,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R (R Z5296 u84 84) u106 106),Z1509,Z1509⟩,⟨Z2668,Z6152,Z2668,Z2668⟩,⟨Z3522,(R (R (R Z7118 u34 34) u94 94) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4938 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,(R Z5406 u86 86),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R (R Z6556 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3793,(R (R Z7249 u34 34) u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z159,(R Z4206 u84 84),(R Z7586 u94 94),Z159⟩,⟨Z1283,(R Z5074 u86 86),Z1283,Z1283⟩,⟨(R Z2236 u99 99),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u127 Z3163 127),(R (R Z6842 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,Z4548,(R (R (R Z7756 u34 34) u98 98) u116 116),Z459⟩,⟨Z1398,(R (R (R (R Z5218 u48 48) u84 84) u87 87) u112 112),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5858 u48 48) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R Z6990 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z710,(R (R (R Z4795 u48 48) u86 86) u112 112),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z6254 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3577,Z7163,Z3577,Z3577⟩⟩,⟨⟨Z934,(R Z4966 u76 76),Z934,Z934⟩,⟨(R u40 Z1940 40),(R Z5479 u87 87),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2981,Z6695,Z2981,Z2981⟩,⟨Z3830,Z7295,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4262 u86 86),(R Z7642 u94 94),(R u1 Z200 1)⟩,⟨Z1300,Z5114,Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5743 u48 48) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3208,(R Z6888 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4636 u48 48) u112 112),(R Z7843 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1414,(R Z5237 u84 84),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z5962,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,(R (R Z7035 u70 70) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z738 15),Z4867,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,(R Z6452 u94 94),Z2787,Z2787⟩,⟨Z3619,Z7190,Z3619,Z3619⟩⟩,⟨⟨Z986,(R (R (R Z4987 u48 48) u76 76) u112 112),Z986,Z986⟩,⟨(R (R Z2025 u99 99) u104 104),(R (R Z5538 u48 48) u112 112),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R Z3016 u106 106),Z6736,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3874,(R (R Z7356 u34 34) u98 98),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7375,(R u1 Z5 1)⟩,⟨Z1025,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1025,Z1025⟩,⟨(R u40 Z2034 40),Z5550,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3045 127),(R Z6745 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4288 u86 86) u106 106),(R (R Z7648 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1305,Z5128,Z1305,Z1305⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5757 u48 48) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3217,(R (R Z6898 u70 70) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5248 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),(R (R Z5990 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R Z7042 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1787,Z1787⟩,⟨Z2800,Z6474,Z2800,Z2800⟩,⟨Z3647,Z7198,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4058 u76 76) u86 86),(R Z7436 u94 94),(R u65 Z27 65)⟩,⟨Z1094,(R (R Z5022 u76 76) u106 106),Z1094,Z1094⟩,⟨Z2108,Z5606,Z2108,Z2108⟩,⟨Z3091,(R Z6768 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4406 u48 48) u112 112),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u15 Z308 15)⟩,⟨(R Z1336 u94 94),Z5164,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2342,(R Z5797 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z589,(R Z4733 u76 76),Z589,Z589⟩,⟨(R Z1496 u94 94),(R Z5275 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),(R Z6084 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7080,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z5386 u48 48) u86 86) u112 112),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R (R (R Z6535 u34 34) u98 98) u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,Z7237,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4172,(R Z7480 u116 116),(R u1 Z91 1)⟩,⟨Z1236,(R Z5059 u84 84),Z1236,Z1236⟩,⟨Z2149,Z5650,Z2149,Z2149⟩,⟨(R Z3122 u116 116),Z6824,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4476,(R (R (R Z7737 u34 34) u98 98) u99 99),(R u1 Z415 1)⟩,⟨Z1381,(R (R Z5197 u84 84) u86 86),Z1381,Z1381⟩,⟨Z2382,(R (R Z5833 u48 48) u112 112),Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R Z6977 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R Z4775 u84 84),Z669,Z669⟩,⟨Z1514,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1514,Z1514⟩,⟨Z2700,Z6188,Z2700,Z2700⟩,⟨Z3539,(R Z7124 u94 94),Z3539,Z3539⟩⟩,⟨⟨Z885,(R (R Z4943 u76 76) u86 86),Z885,Z885⟩,⟨Z1922,(R Z5415 u86 86),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R (R Z6561 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3810,(R (R Z7256 u34 34) u98 98),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z174,(R Z4224 u84 84),(R (R Z7595 u34 34) u98 98),Z174⟩,⟨Z1289,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1289,Z1289⟩,⟨Z2244,Z5708,Z2244,Z2244⟩,⟨Z3177,(R (R Z6847 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z480,(R (R Z4574 u48 48) u112 112),(R (R Z7761 u34 34) u98 98),Z480⟩,⟨Z1403,(R Z5225 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2509 49),(R (R Z5869 u48 48) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R (R (R Z6996 u34 34) u70 70) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4819 u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1606,(R (R Z5333 u86 86) u106 106),Z1606,Z1606⟩,⟨Z2767,(R Z6308 u94 94),Z2767,Z2767⟩,⟨Z3593,Z7175,Z3593,Z3593⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z4972 u76 76) u106 106),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z5499 u48 48) u87 87) u112 112),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨Z2992,(R Z6716 u70 70),Z2992,Z2992⟩,⟨Z3854,(R Z7332 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R Z7396 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5003 u76 76),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u40 Z2042 40),(R (R Z5562 u48 48) u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z3056 127),Z6751,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,(R Z4302 u86 86),(R Z7655 u99 99),Z261⟩,⟨Z1314,Z5138,Z1314,Z1314⟩,⟨Z2318,(R Z5768 u106 106),Z2318,Z2318⟩,⟨(R Z3227 u94 94),(R Z6905 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4680 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5258 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2543 49),(R Z6031 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7051,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4899 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1823 40),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2804 u86 86),Z6492,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3663,(R Z7216 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R Z7442 u94 94),(R u65 Z32 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2130 u106 106),Z5615,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3097,Z6777,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z331 79),Z4422,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u79 Z331 79)⟩,⟨(R Z1340 u94 94),(R Z5177 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2347,(R (R Z5803 u48 48) u112 112),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4742 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1502,Z1502⟩,⟨(R (R Z2645 u99 99) u116 116),Z6124,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3498,(R Z7107 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4926 u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,(R (R Z5390 u86 86) u106 106),Z1894,Z1894⟩,⟨(R u40 Z2871 40),(R (R Z6540 u34 34) u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3739,(R Z7242 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,(R Z7567 u94 94),(R u65 Z116 65)⟩,⟨Z1259,(R Z5063 u84 84),Z1259,Z1259⟩,⟨Z2189,(R (R Z5659 u48 48) u112 112),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4498 u48 48) u112 112),(R (R Z7743 u34 34) u98 98),(R u65 Z440 65)⟩,⟨Z1390,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1390,Z1390⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z6981 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R (R (R Z4780 u48 48) u84 84) u112 112),Z689,Z689⟩,⟨Z1518,(R (R Z5313 u86 86) u87 87),Z1518,Z1518⟩,⟨(R u49 Z2707 49),(R (R Z6195 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R (R Z7129 u34 34) u98 98),Z3553,Z3553⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z4950 u76 76) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z1927 40),(R Z5433 u87 87),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2955 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3816,(R Z7284 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4240 u48 48) u84 84) u112 112),(R (R (R Z7633 u34 34) u94 94) u98 98),(R Z190 u84 84)⟩,⟨Z1293,Z5104,Z1293,Z1293⟩,⟨Z2251,(R (R Z5721 u48 48) u112 112),Z2251,Z2251⟩,⟨Z3196,(R Z6875 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z485,Z4604,(R (R Z7765 u34 34) u98 98),Z485⟩,⟨Z1407,(R Z5229 u84 84),Z1407,Z1407⟩,⟨(R u113 Z2526 113),Z5883,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R (R Z7000 u34 34) u70 70) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4849,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R Z5339 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2775,Z6404,Z2775,Z2775⟩,⟨Z3602,(R Z7179 u99 99),Z3602,Z3602⟩⟩,⟨⟨Z973,(R Z4976 u76 76),Z973,Z973⟩,⟨Z1977,(R Z5514 u106 106),Z1977,Z1977⟩,⟨Z3004,(R (R Z6722 u70 70) u99 99),Z3004,Z3004⟩,⟨Z3861,Z7341,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R (R Z7424 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R Z1075 u87 87),(R Z5011 u76 76),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5571 u106 106),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3063 127),Z6756,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z267,(R Z4324 u87 87),Z7678,Z267⟩,⟨Z1322,Z5147,Z1322,Z1322⟩,⟨Z2328,(R (R Z5783 u48 48) u112 112),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z6909 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R (R Z4696 u48 48) u112 112),Z579,Z579⟩,⟨Z1454,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2550 49),(R Z6056 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7057 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),(R Z4907 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R (R Z5375 u86 86) u106 106),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R (R Z6500 u94 94) u99 99),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3690,Z7226,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R Z7447 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R (R Z5628 u48 48) u112 112),Z2135,Z2135⟩,⟨Z3109,Z6788,Z3109,Z3109⟩⟩,⟨⟨(R Z349 u87 87),(R Z4444 u106 106),(R Z7723 u94 94),(R Z349 u87 87)⟩,⟨Z1364,(R (R Z5188 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2355,(R (R Z5813 u48 48) u112 112),Z2355,Z2355⟩,⟨(R u127 Z3258 127),(R Z6942 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4751 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1506,Z1506⟩,⟨Z2665,(R (R Z6131 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3512,(R Z7115 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,(R (R Z5400 u86 86) u106 106),Z1905,Z1905⟩,⟨(R u88 Z2900 88),(R (R Z6551 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3767,(R Z7246 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4196 u84 84) u87 87),(R (R (R Z7578 u34 34) u94 94) u98 98),Z141⟩,⟨Z1265,(R (R (R Z5069 u48 48) u84 84) u112 112),Z1265,Z1265⟩,⟨Z2218,Z5671,Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z6837 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R (R Z7747 u34 34) u98 98),(R u65 Z449 65)⟩,⟨Z1395,(R (R Z5207 u84 84) u86 86),Z1395,Z1395⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R (R Z5849 u48 48) u106 106) u112 112),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z694,(R Z4787 u86 86),Z694,Z694⟩,⟨Z1526,(R (R Z5317 u86 86) u87 87),Z1526,Z1526⟩,⟨(R u113 Z2732 113),(R Z6222 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,(R (R (R Z7134 u34 34) u98 98) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4956 u76 76) u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1934,(R Z5470 u87 87),Z1934,Z1934⟩,⟨Z2965,Z6668,Z2965,Z2965⟩,⟨Z3827,(R Z7290 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R Z4250 u84 84),(R Z7639 u94 94),Z194⟩,⟨Z1297,Z5109,Z1297,Z1297⟩,⟨Z2258,(R (R (R Z5734 u48 48) u106 106) u112 112),Z2258,Z2258⟩,⟨Z3201,(R Z6881 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4624 u106 106),(R Z7786 u99 99),(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,(R Z5234 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R (R Z5915 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R Z7028 u70 70) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R Z4861 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1655 u94 94),(R Z5343 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2779,Z6428,Z2779,Z2779⟩,⟨Z3615,(R Z7185 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z980,(R Z4981 u76 76),Z980,Z980⟩,⟨Z1989,Z5532,Z1989,Z1989⟩,⟨Z3013,(R Z6729 u70 70),Z3013,Z3013⟩,⟨Z3866,(R (R Z7350 u94 94) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u106 106),Z7432,(R u65 Z23 65)⟩,⟨Z1084,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1084,Z1084⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z5582 u48 48) u112 112),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3082,Z6762,Z3082,Z3082⟩⟩,⟨⟨Z271,(R (R (R Z4356 u48 48) u87 87) u112 112),(R Z7685 u116 116),Z271⟩,⟨Z1329,Z5154,Z1329,Z1329⟩,⟨Z2338,Z5791,Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R Z6915 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z585,(R (R Z4716 u48 48) u112 112),Z585,Z585⟩,⟨Z1491,(R Z5269 u84 84),Z1491,Z1491⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z6062 u34 34) u70 70) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3465,(R Z7071 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4912 u76 76),Z758,Z758⟩,⟨Z1838,(R Z5380 u86 86),Z1838,Z1838⟩,⟨(R u127 Z2834 127),(R Z6519 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,Z7230,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4126 u86 86),(R (R Z7451 u34 34) u98 98),(R u1 Z43 1)⟩,⟨(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R Z5054 u76 76),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88)⟩,⟨Z2142,(R (R Z5643 u48 48) u112 112),Z2142,Z2142⟩,⟨(R Z3118 u116 116),Z6817,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4456 u48 48) u112 112),(R (R Z7730 u94 94) u116 116),(R u88 Z396 88)⟩,⟨Z1371,(R (R (R Z5193 u84 84) u86 86) u87 87),Z1371,Z1371⟩,⟨Z2365,(R Z5821 u106 106),Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4768 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5297 u84 84) u106 106),Z1510,Z1510⟩,⟨Z2670,Z6155,Z2670,Z2670⟩,⟨Z3528,(R (R Z7119 u94 94) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4939 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1913,Z1913⟩,⟨(R u49 Z2921 49),(R (R (R Z6557 u34 34) u98 98) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3794,(R (R Z7251 u34 34) u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z160,(R Z4208 u84 84),(R Z7587 u94 94),Z160⟩,⟨Z1285,(R Z5075 u86 86),Z1285,Z1285⟩,⟨(R Z2237 u99 99),(R (R Z5694 u48 48) u112 112),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u127 Z3164 127),(R (R Z6843 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,Z4550,(R (R Z7757 u34 34) u98 98),Z471⟩,⟨Z1399,(R (R Z5220 u84 84) u87 87),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5859 u48 48) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R (R Z6991 u70 70) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4797 u86 86),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5329 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R (R Z6256 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7164 u116 116),Z3578,Z3578⟩⟩,⟨⟨Z935,(R Z4967 u76 76),Z935,Z935⟩,⟨Z1944,(R (R (R Z5484 u48 48) u87 87) u112 112),Z1944,Z1944⟩,⟨Z2984,Z6712,Z2984,Z2984⟩,⟨Z3842,(R Z7296 u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4266 u86 86),(R (R (R Z7643 u34 34) u98 98) u99 99),(R u1 Z201 1)⟩,⟨Z1301,Z5115,Z1301,Z1301⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5747 u48 48) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3209,(R Z6889 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z512,Z4637,(R Z7846 u116 116),Z512⟩,⟨Z1421,(R Z5238 u84 84),Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z5964,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,(R Z7036 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),Z4868,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,(R (R Z6453 u34 34) u98 98),Z2790,Z2790⟩,⟨Z3620,(R Z7191 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z990,(R Z4988 u76 76),Z990,Z990⟩,⟨(R Z2027 u104 104),Z5540,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3017 u106 106),(R Z6737 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3875,(R (R (R Z7359 u34 34) u98 98) u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R Z7389 u116 116),(R u1 Z6 1)⟩,⟨Z1031,(R Z4999 u76 76),Z1031,Z1031⟩,⟨(R u40 Z2036 40),(R Z5552 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3049 127),Z6746,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4290 u86 86),(R (R (R Z7649 u34 34) u98 98) u116 116),(R u65 Z238 65)⟩,⟨Z1306,(R (R Z5134 u48 48) u112 112),Z1306,Z1306⟩,⟨Z2295,Z5759,Z2295,Z2295⟩,⟨Z3220,(R Z6899 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z551 79),(R Z4672 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u84 84),(R Z5249 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2540 113),(R (R Z5991 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R (R Z7043 u34 34) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4890 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R Z5363 u86 86),Z1788,Z1788⟩,⟨(R Z2801 u86 86),Z6476,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,(R Z7199 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4060 u76 76) u86 86),(R Z7439 u94 94),(R u65 Z28 65)⟩,⟨Z1095,(R (R (R Z5025 u48 48) u76 76) u112 112),Z1095,Z1095⟩,⟨Z2109,Z5608,Z2109,Z2109⟩,⟨Z3093,Z6774,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4408 u48 48) u112 112),(R (R (R Z7692 u34 34) u94 94) u98 98),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),(R (R Z5168 u48 48) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2343,(R (R (R Z5798 u48 48) u106 106) u112 112),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z590,(R (R Z4734 u76 76) u84 84),Z590,Z590⟩,⟨(R Z1497 u94 94),(R Z5276 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6100 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R (R Z7097 u34 34) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4923 u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,(R Z5387 u86 86),Z1873,Z1873⟩,⟨(R Z2855 u87 87),(R (R (R Z6536 u34 34) u98 98) u99 99),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3719,(R (R (R Z7238 u34 34) u94 94) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4174 u48 48) u112 112),Z7481,(R u1 Z92 1)⟩,⟨Z1238,(R Z5060 u84 84),Z1238,Z1238⟩,⟨Z2152,Z5653,Z2152,Z2152⟩,⟨(R Z3123 u116 116),(R Z6826 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4480,(R (R (R (R Z7738 u34 34) u98 98) u99 99) u116 116),(R u1 Z426 1)⟩,⟨Z1387,(R (R Z5198 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2383,(R (R Z5834 u48 48) u112 112),Z2383,Z2383⟩,⟨(R u63 Z3269 63),(R Z6978 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z4777 u84 84) u106 106),Z671,Z671⟩,⟨Z1515,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2701 49),(R Z6190 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R (R Z7125 u94 94) u116 116),Z3540,Z3540⟩⟩,⟨⟨Z887,(R (R (R Z4945 u76 76) u86 86) u106 106),Z887,Z887⟩,⟨Z1923,(R Z5416 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3811,(R Z7263 u99 99),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z180,(R Z4232 u84 84),(R (R Z7596 u34 34) u98 98),Z180⟩,⟨Z1290,(R Z5086 u86 86),Z1290,Z1290⟩,⟨Z2245,(R (R Z5713 u48 48) u112 112),Z2245,Z2245⟩,⟨Z3184,(R (R Z6853 u99 99) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z482,(R (R Z4576 u48 48) u112 112),(R (R Z7762 u34 34) u98 98),Z482⟩,⟨Z1404,(R Z5226 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R (R Z5870 u48 48) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R (R (R Z6997 u34 34) u70 70) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4822 u48 48) u112 112),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1627 u24 24),(R Z5334 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2768,(R (R Z6310 u34 34) u98 98),Z2768,Z2768⟩,⟨Z3594,Z7176,Z3594,Z3594⟩⟩,⟨⟨(R Z967 u84 84),(R Z4973 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5506 u87 87),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2995,(R Z6719 u70 70),Z2995,Z2995⟩,⟨Z3858,(R (R Z7333 u34 34) u98 98),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7411,(R u1 Z12 1)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R Z5005 u76 76) u106 106),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u40 Z2043 40),(R Z5566 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z3057 127),Z6752,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,(R Z4306 u86 86),(R (R Z7657 u99 99) u116 116),Z262⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨Z2319,(R (R (R Z5770 u48 48) u106 106) u112 112),Z2319,Z2319⟩,⟨(R Z3228 u94 94),(R (R Z6906 u70 70) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),Z4684,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z5259 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z6032 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7052,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4900 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1824 40),(R Z5371 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2805 u86 86),(R (R (R Z6494 u34 34) u94 94) u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3665,(R (R Z7217 u34 34) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4096 u76 76) u106 106),(R Z7443 u94 94),(R u65 Z34 65)⟩,⟨(R Z1150 u24 24),(R Z5033 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5621 u48 48) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3100,Z6781,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),Z4424,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5179 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2348,(R (R Z5807 u48 48) u112 112),Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R (R (R Z6936 u34 34) u70 70) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z5282 u84 84),Z1503,Z1503⟩,⟨Z2656,(R Z6128 u94 94),Z2656,Z2656⟩,⟨Z3505,(R (R Z7108 u34 34) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4927 u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1896,Z1896⟩,⟨(R u40 Z2873 40),(R (R Z6546 u34 34) u98 98),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3756,(R Z7243 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,(R (R Z7568 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1260,(R Z5064 u84 84),Z1260,Z1260⟩,⟨Z2191,Z5662,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z6834 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4500 u48 48) u112 112),(R (R Z7744 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1392,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z1392,Z1392⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5846 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R Z4782 u84 84),Z690,Z690⟩,⟨Z1519,(R (R Z5314 u86 86) u87 87),Z1519,Z1519⟩,⟨(R u49 Z2719 49),(R (R Z6196 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3557,(R (R Z7131 u34 34) u98 98),Z3557,Z3557⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z4951 u76 76) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z1928 40),(R Z5441 u87 87),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2956 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3817,Z7285,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4242 u84 84),(R (R Z7634 u94 94) u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨Z1294,Z5105,Z1294,Z1294⟩,⟨Z2252,Z5723,Z2252,Z2252⟩,⟨Z3198,Z6876,Z3198,Z3198⟩⟩,⟨⟨Z491,(R (R Z4606 u48 48) u112 112),(R (R (R Z7766 u34 34) u98 98) u116 116),Z491⟩,⟨Z1408,(R Z5230 u84 84),Z1408,Z1408⟩,⟨(R u113 Z2527 113),Z5895,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R (R Z7006 u70 70) u99 99) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4855 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R Z5340 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2776,(R Z6408 u94 94),Z2776,Z2776⟩,⟨Z3603,Z7180,Z3603,Z3603⟩⟩,⟨⟨Z974,(R Z4977 u76 76),Z974,Z974⟩,⟨(R u40 Z1978 40),(R (R Z5517 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3006,(R Z6726 u70 70),Z3006,Z3006⟩,⟨Z3862,Z7342,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u84 84),(R Z7425 u99 99),(R u65 Z20 65)⟩,⟨Z1081,(R Z5012 u76 76),Z1081,Z1081⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z5573 u48 48) u112 112),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨Z268,(R Z4332 u87 87),(R Z7679 u116 116),Z268⟩,⟨Z1323,Z5148,Z1323,Z1323⟩,⟨Z2329,(R (R Z5784 u48 48) u112 112),Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z6912 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z580,Z4708,Z580,Z580⟩,⟨Z1470,(R Z5266 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2572 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R (R Z7058 u34 34) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),(R Z4909 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1835 40),(R Z5376 u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2814 63),(R Z6504 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3691,(R Z7227 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4108 u48 48) u76 76) u112 112),(R (R Z7448 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u88 Z1228 88),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2137,(R (R (R Z5634 u48 48) u106 106) u112 112),Z2137,Z2137⟩,⟨Z3110,(R Z6790 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z353,Z4448,(R (R Z7724 u94 94) u116 116),Z353⟩,⟨Z1366,(R (R Z5189 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2356,Z5814,Z2356,Z2356⟩,⟨(R u127 Z3259 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4758,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,(R (R Z5293 u84 84) u106 106),Z1507,Z1507⟩,⟨Z2666,(R (R Z6132 u34 34) u98 98),Z2666,Z2666⟩,⟨Z3517,Z7116,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4935 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R (R Z5401 u86 86) u106 106),Z1906,Z1906⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6552 u34 34) u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3773,(R Z7247 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z152,(R Z4202 u84 84),(R Z7583 u94 94),Z152⟩,⟨Z1268,(R Z5071 u84 84),Z1268,Z1268⟩,⟨Z2219,Z5679,Z2219,Z2219⟩,⟨(R u127 Z3154 127),(R (R (R Z6839 u34 34) u98 98) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4528 u106 106),(R (R Z7754 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1396,(R (R Z5210 u84 84) u87 87),Z1396,Z1396⟩,⟨Z2401,(R (R Z5853 u48 48) u112 112),Z2401,Z2401⟩,⟨(R u127 Z3299 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,(R Z4789 u86 86),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5318 u86 86) u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),Z6228,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3572,(R (R Z7135 u34 34) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z917,(R (R (R (R Z4962 u48 48) u76 76) u87 87) u112 112),Z917,Z917⟩,⟨(R u40 Z1938 40),(R (R (R Z5477 u48 48) u87 87) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2977,Z6684,Z2977,Z2977⟩,⟨Z3828,(R Z7291 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4258 u86 86),(R (R Z7640 u94 94) u116 116),(R u1 Z195 1)⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨Z2262,(R Z5737 u106 106),Z2262,Z2262⟩,⟨Z3202,(R Z6884 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4632,(R (R Z7794 u99 99) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R Z5235 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z5939,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7029 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4864 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,Z6444,Z2781,Z2781⟩,⟨Z3616,Z7186,Z3616,Z3616⟩⟩,⟨⟨Z984,(R Z4982 u76 76),Z984,Z984⟩,⟨Z2019,Z5533,Z2019,Z2019⟩,⟨(R Z3014 u106 106),Z6731,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3868,(R Z7351 u94 94),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4034 u48 48) u112 112),Z7433,(R u65 Z24 65)⟩,⟨Z1085,(R Z5018 u76 76),Z1085,Z1085⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨Z3085,Z6763,Z3085,Z3085⟩⟩,⟨⟨Z272,Z4374,(R Z7686 u116 116),Z272⟩,⟨Z1330,Z5155,Z1330,Z1330⟩,⟨Z2339,(R (R Z5792 u48 48) u112 112),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z6916 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R (R Z4718 u48 48) u112 112),Z586,Z586⟩,⟨Z1492,(R (R Z5270 u84 84) u106 106),Z1492,Z1492⟩,⟨Z2594,(R (R (R Z6063 u34 34) u70 70) u98 98),Z2594,Z2594⟩,⟨Z3467,(R (R Z7072 u34 34) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u116 116),(R Z5381 u86 86),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6527 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,Z7233,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R (R Z7452 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1233 u84 84) u87 87) 88),(R Z5056 u76 76),(R u88 (R (R Z1233 u84 84) u87 87) 88),(R u88 (R (R Z1233 u84 84) u87 87) 88)⟩,⟨Z2143,(R (R Z5647 u48 48) u112 112),Z2143,Z2143⟩,⟨(R Z3119 u116 116),(R Z6818 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4458,(R (R Z7731 u94 94) u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨Z1375,(R (R Z5194 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2366,(R (R Z5824 u48 48) u112 112),Z2366,Z2366⟩,⟨Z3264,(R (R (R Z6972 u34 34) u70 70) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4771 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1511,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1511,Z1511⟩,⟨Z2671,Z6163,Z2671,Z2671⟩,⟨Z3531,(R Z7120 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4940 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1918,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R (R (R Z6558 u34 34) u98 98) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3795,(R (R Z7253 u34 34) u98 98),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z161,(R Z4210 u84 84),(R (R Z7589 u34 34) u98 98),Z161⟩,⟨Z1286,(R Z5078 u86 86),Z1286,Z1286⟩,⟨(R Z2240 u99 99),(R (R Z5698 u48 48) u112 112),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u127 Z3165 127),(R (R Z6844 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,Z4560,(R (R Z7758 u34 34) u98 98),Z472⟩,⟨Z1400,(R Z5222 u84 84),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5863 u48 48) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R (R (R Z6992 u34 34) u70 70) u98 98) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z719 u70 70),(R Z4803 u87 87),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5330 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6283 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,Z7165,Z3579,Z3579⟩⟩,⟨⟨Z941,(R Z4968 u76 76),Z941,Z941⟩,⟨Z1958,(R (R Z5489 u87 87) u106 106),Z1958,Z1958⟩,⟨Z2987,(R Z6713 u70 70),Z2987,Z2987⟩,⟨Z3845,(R Z7304 u116 116),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4270 u86 86),(R (R Z7644 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1302,(R Z5120 u106 106),Z1302,Z1302⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5749 u48 48) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3211,(R (R Z6890 u70 70) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),Z4648,(R Z7847 u116 116),(R u15 Z518 15)⟩,⟨Z1424,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2535 113),Z5968,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4872 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5353 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2791,(R (R Z6454 u34 34) u98 98),Z2791,Z2791⟩,⟨Z3642,(R (R Z7192 u34 34) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R Z991 u24 24),(R Z4989 u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5544 u106 106),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z6738 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3876,(R (R Z7360 u34 34) u98 98),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28159 ok28159)
