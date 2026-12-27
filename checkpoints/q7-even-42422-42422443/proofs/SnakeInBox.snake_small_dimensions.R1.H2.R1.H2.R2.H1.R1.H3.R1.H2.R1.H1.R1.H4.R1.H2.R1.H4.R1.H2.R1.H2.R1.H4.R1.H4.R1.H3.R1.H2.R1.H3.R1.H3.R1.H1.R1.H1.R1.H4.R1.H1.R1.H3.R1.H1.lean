import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748316999696) (lf 57349) (lf 57349)) (node (lf 4093943821) (lf 981883680853491740) (lf 4093943821) (lf 4093943821)) (node (lf 133605092909203) (lf 122608700391484) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 891806189405683748) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490004103) (lf 1080971124630487086) (lf 13490004103) (lf 13490004103)) (node (lf 7852171285) (lf 7527172400960118521908) (lf 7852171285) (lf 7852171285)) (node (lf 136354476007624) (lf 7748299118475156291592) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846332141) (lf 972870983906459690) (lf 16846332141) (lf 16846332141))) (node (node (lf 5570453523) (lf 837748699420655632) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 8265123241897275113548) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 76969840771084) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8707773037675025088580) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 109963377180726) (lf 1564833) (lf 1564833)) (node (lf 1044945627757707400) (lf 1099000914021089292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016073) (lf 8707854071681992327180) (lf 16712016073) (lf 16712016073)) (node (lf 3440975) (lf 8707908156658962727000) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 963875879145439260) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1098986074036666436) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 134148203708452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 927847087293972544) (lf 13624500363) (lf 13624500363)) (node (lf 855784546461073558) (lf 7527136375461634375738) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 93467615510536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 8707809052178392956970) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981059645553156114) (lf 918813494458548240) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1026932878649893058) (lf 9150666044325327929434) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258149) (lf 7231889365801174908940) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8707854102468317904964) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 109964048269376) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 122607492284452) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 7231871355800711905300) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 2483200005) (lf 16644595832) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 1117005965339246620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 1062960575552520266) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 15838576676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112159850864772) (lf 981897981551394894) (lf 112159850864772) (lf 112159850864772)) (node (lf 94905178124558541550600218) (lf 8855355995265201438784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155916) (lf 8117450172732132589576) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034801) (lf 13153894460) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 13825064988) (lf 14429905047) (lf 14429905047)) (node (lf 127008023109831) (lf 12818907144) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1098955282677465100) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 8707908146763358076998) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912193109418018) (lf 136352864600136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124504285601103884) (lf 129755190755364) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194343) (lf 7969876226739257507860) (lf 16175194343) (lf 16175194343)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 131952334995484) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 8265006131814288850990) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1099000918718709842) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284712) (lf 1062940778772791334) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892706439) (lf 1117024662070427760) (lf 13892706439) (lf 13892706439)) (node (lf 4362575901) (lf 9150666030031676768320) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 134149546344456) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 16375513148) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 123156980039726) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 882810539720867852) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 8117477196528920117260) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 127557845188696) (lf 3195205) (lf 3195205))) (node (node (lf 3959808043) (lf 131955757547606) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1004410480452206634) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 8117513229723985657876) (lf 16175194349) (lf 16175194349)) (lf 3424633)))) (node (node (node (node (lf 548869) (lf 107212048072720) (lf 548869) (lf 548869)) (node (lf 1351139265865924644) (lf 864793387331960860) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1089988771729391762) (lf 127556167467068) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306159701) (lf 990885382684229668) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 900799099506311300) (lf 927848737836482614) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987297813) (lf 8855337974269622157364) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 9002677715489687502856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985309) (lf 1098971775351881770) (lf 17248985309) (lf 17248985309))) (node (node (lf 14161191059) (lf 981863889643995152) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 981897974504915022) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 972854491231846412) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 127556503011396) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 117659958689846) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 105013293056020) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763)) (lf 3162451))) (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 1581231) (lf 1116998268757737500) (lf 1581231) (lf 1581231)) (node (lf 64327403610181) (lf 14966898758) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 990899676335603748) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143965709) (lf 927851485340483656) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653868811560468630) (lf 8855301948771138011194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 8560090965708674318344) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 11945869362) (lf 2105567) (lf 2105567))) (node (node (lf 98966046916740) (lf 8855401004873196158992) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878448541828) (lf 860264503768612872) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 8117333081340843999244) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531856) (lf 117660629778496) (lf 123158188531856) (lf 123158188531856)) (node (lf 8634058124478159274122) (lf 122608700391460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144652) (lf 93468420816916) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 107214463729692) (lf 10000343173) (lf 10000343173)) (node (lf 133602945179827) (lf 136347495596060) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 14497079384) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131113) (lf 1062964968028782628) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154255887) (lf 1080977173353726030) (lf 3154255887) (lf 3154255887)) (node (lf 1126004372998078634) (lf 9150512907644345892928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 7969885227341442498568) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 1098986069003108412) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 15033171996) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 1044940126038065160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 7748515293456293724172) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 127556905664586) (lf 3391803) (lf 3391803))) (node (node (lf 11745419399) (lf 119860458373196) (lf 11745419399) (lf 11745419399)) (node (lf 130306960629963) (lf 1004410480183771174) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 878301994572759086) (lf 13355835527) (lf 13355835527)) (node (lf 7852171315) (lf 9150485876150976970798) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769429) (lf 5460866824533992112136) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410180968664) (lf 108862791794726) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1224996691971784716) (lf 100065222246416) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516151) (lf 9150503904843137646664) (lf 516151) (lf 516151)) (node (lf 1153045214564909216) (lf 8707836055084459556872) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3285391) (lf 1044953867785797692) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 102266661453876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 909832137485139980) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145191) (lf 120955675049996) (lf 16175145191) (lf 16175145191)) (node (lf 3342661) (lf 129757136912476) (lf 3342661) (lf 3342661))) (node (node (lf 129205167022219) (lf 136355548954736) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813078204559) (lf 1044940128319766570) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 9002983966861419020308) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 102260219002908) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 1004411581708681284) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434528969722038816768052) (lf 11945787428) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9597722763) (lf 1116992774085738550) (lf 9597722763) (lf 9597722763)) (node (lf 134152566751380) (lf 981883680853753908) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139083) (lf 891787497707962376) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754267570412) (lf 108863060230186) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 14161240211) (lf 7527082309176361648144) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943860034904130) (lf 981902372551442516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 1098955282677268492) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 8117513256112264724548) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 105565599039546) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 12819005460) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 909808493555646484) (lf 15906726091) (lf 15906726091)) (lf 3408215))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 1581201) (lf 1008916274136809500) (lf 1581201) (lf 1581201)) (node (lf 51132995510293) (lf 1004423676470984774) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 13288128548) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 112163272949836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120705077) (lf 9150566947541339553850) (lf 8120705077) (lf 8120705077)) (node (lf 53332555767885) (lf 9127297032) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056415) (lf 108863597101106) (lf 2056415) (lf 2056415))) (node (node (lf 98966046916740) (lf 9150666003643397701648) (lf 98966046916740) (lf 98966046916740)) (node (lf 98530627489893313900199942) (lf 1004393985495842824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 801717703512834060) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 120959567364166) (lf 3359023) (lf 3359023))) (node (node (lf 417827) (lf 136352327729216) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 122609103093796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 7969795161945964691476) (lf 16175177933) (lf 16175177933)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 112161125400604) (lf 13221666949) (lf 13221666949)) (node (lf 133603213631667) (lf 1117012562409111580) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 15571083368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 1098997064119549988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 131954482479188) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 8265105220901695832128) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 111059801817096) (lf 1827023) (lf 1827023)) (node (lf 2105569) (lf 1062958370958917692) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 100067235512366) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 1004384090159480844) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 8707745985290935238668) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 8707854105766852788298) (lf 3375425) (lf 3375425))) (node (node (lf 15503515783) (lf 13825114190) (lf 15503515783) (lf 15503515783)) (node (lf 121509793800333) (lf 1004418176765280294) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 111060607123476) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 918841538044854318) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 6863008549512073887796) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930391) (lf 76974940848136) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056427) (lf 127554489745446) (lf 2056427) (lf 2056427))) (node (node (lf 9731956873) (lf 112159850332176) (lf 9731956873) (lf 9731956873)) (node (lf 1564855) (lf 1117002666804412488) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 1062977062656868412) (lf 3178761) (lf 3178761))) (node (node (lf 270359) (lf 113261777895476) (lf 270359) (lf 270359)) (node (lf 119310502125705) (lf 945860934504169484) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 7969939272735994298380) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293511) (lf 134156257230956) (lf 3293511) (lf 3293511))) (node (node (lf 1053944578863022218) (lf 1080959575597105180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 122607492366386) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 9003056024455457079316) (lf 7718199347) (lf 7718199347)) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 11745452175) (lf 900825483422728220) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 1004421477313478724) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320629) (lf 491556) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 3691405351) (lf 8855446060660679245876) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029675210) (lf 1062924286098178056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140753864851676) (lf 127554758180906) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 46731190509587) (lf 8855301925681393827856) (lf 46731190509587) (lf 46731190509587)) (node (lf 125907840344261) (lf 1117015860944044116) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 8560262135479863541828) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 119859250413626) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 1099000914557960212) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 990873288056274964) (lf 16846250187) (lf 16846250187)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (node (lf 131954281660560) (lf 981896874993221660) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 1099000917913403462) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 14093533220) (lf 16577880247) (lf 16577880247))) (node (node (lf 918813498284261508) (lf 1080976073842098252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 900825484228100160) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 7305793433487435923464) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023615) (lf 134152364916786) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 12482723868) (lf 12282159251) (lf 12282159251)) (node (lf 127007486189767) (lf 882810539452432392) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 945832893065166860) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 9002956972751445442630) (lf 3162419) (lf 3162419))) (node (node (lf 3557072901) (lf 117661166649416) (lf 3557072901) (lf 3557072901)) (node (lf 59929625468997) (lf 122609640030244) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 1098959680723976212) (lf 7584211023) (lf 7584211023)) (lf 3260777))) (node (node (node (lf 2617319431) (lf 13086916636) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 7379508373079091216430) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777753) (lf 16376389748) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 765703200144965670) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892722831) (lf 1080983770423492698) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504349) (lf 8855419045659984740416) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 118756383326216) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249018049) (lf 14496235580) (lf 17249018049) (lf 17249018049))) (node (node (lf 981886983751221386) (lf 112161863598126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57730333745223) (lf 860280996711710732) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 7969885229540465754124) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 127557442535506) (lf 3506497) (lf 3506497))) (node (node (lf 1908903) (lf 15033172052) (lf 1908903) (lf 1908903)) (node (lf 990904631520952460) (lf 1099000915765919782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723052) (lf 127553281785876) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3277173))) (node (node (node (lf 1188989884648439812) (lf 963877534318641198) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094074901) (lf 7379535397975390371892) (lf 4094074901) (lf 4094074901)) (node (lf 123159866687688) (lf 666607514057605128) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315707) (lf 8707836071577133973542) (lf 16846315707) (lf 16846315707))) (node (node (lf 720655664502898824) (lf 123154966773776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140750441922720) (lf 9150666034429723279432) (lf 140750441922720) (lf 140750441922720)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 8117459212916736180292) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614215221262) (lf 123157382692916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595131529) (lf 1044940126306500620) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 8117540246923703418892) (lf 15638241481) (lf 15638241481)) (node (lf 3244363) (lf 8560280157574954451026) (lf 3244363) (lf 3244363))) (node (node (lf 7315218469) (lf 900818886352863260) (lf 7315218469) (lf 7315218469)) (node (lf 102157552558725185994768402) (lf 945860937054306354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 11140382756) (lf 16443662515) (lf 16443662515)) (lf 783715955024183312))))) (node (node (node (node (node (lf 90117) (lf 900809545336029200) (lf 90117) (lf 90117)) (node (lf 7315365925) (lf 1008905279020367900) (lf 7315365925) (lf 7315365925)) (node (lf 133605361344659) (lf 108864469516348) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 11408850980) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731907717) (lf 837768497676632116) (lf 9731907717) (lf 9731907717)) (node (lf 33538661720085) (lf 7600959377255090946100) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 7969660047360073564168) (lf 1794139) (lf 1794139)) (node (lf 16846332125) (lf 990885382684377130) (lf 16846332125) (lf 16846332125))) (node (node (lf 10134659219) (lf 900799095143366672) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 9150566957436944203852) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 882782497342259212) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 115461874925636) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 112162400469046) (lf 1269911) (lf 1269911)) (node (lf 8560262138234951729288) (lf 105013292859412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 9003001976861882023948) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457359) (lf 9003074085033454960744) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 981890277923356700) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 1099000917779185732) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 13153894436) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161190) (lf 7600923351756606799930) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 7969759126551875895304) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8707836073776157229098) (lf 2105595) (lf 2105595))) (node (node (lf 10182981059645083369476) (lf 9150503874056812068880) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 918844288368394372) (lf 9150666047623862812768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 93467883945996) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 9003002007648207601732) (lf 3326245) (lf 3326245))) (node (node (lf 12953329809) (lf 112163071557696) (lf 12953329809) (lf 12953329809)) (node (lf 8043708269824413548682) (lf 12818284580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722712141) (lf 91269397528596) (lf 62129722712141) (lf 62129722712141)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 95668450738204) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 119852807913500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1098989372571549770) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 16375513124) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 1008919577168183374) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 9150503900445091135552) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 8560172030501967134728) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 972885277557686332) (lf 8658034785) (lf 8658034785))) (node (node (lf 963870385950048390) (lf 688156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 118211393151111) (lf 14966390792) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663)) (node (lf 3309881) (lf 115462277578826) (lf 3309881) (lf 3309881))) (node (node (lf 10847144907794593103878) (lf 113263388508236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 134153237332004) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 8117450179329202356244) (lf 16175194319) (lf 16175194319)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 131954482479132) (lf 11208302727) (lf 11208302727)) (node (lf 4094074931) (lf 8855301942174068244526) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769431) (lf 1099000919121363032) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284696) (lf 107763280150566) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 9663905808) (lf 13892968591) (lf 13892968591)) (node (lf 4094074909) (lf 918844280784126024) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764448) (lf 7969939270536971042824) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195139) (lf 1062964968028782652) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 131953073193006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 1004410478438940684) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 8707773006888699510796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227973) (lf 129756868477016) (lf 3227973) (lf 3227973))) (node (node (lf 102816082649227) (lf 136353804124246) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 891817740988891178) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 8560235087493820203028) (lf 16175194345) (lf 16175194345)) (lf 3449251)))) (node (node (node (node (lf 90119) (lf 981891930814890000) (lf 90119) (lf 90119)) (node (lf 1351139265865924620) (lf 900822184887795740) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1089990970752647314) (lf 129755190755388) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 1044928579017981988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2885787659) (lf 107214598209590) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 918833285667848244) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 765686706262540296) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248919773) (lf 107763548586026) (lf 17248919773) (lf 17248919773))) (node (node (lf 12013723795) (lf 1008885487810871312) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1008919572671791182) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 990868890009763852) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 129755526299716) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 123157516910646) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 122605479100436) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 801722100888141844) (lf 7181262891) (lf 7181262891)) (lf 3293523))) (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 1433745) (lf 918844280247222300) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 945864786217418822) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1044942872669356068) (lf 8121147447) (lf 8121147447))) (node (node (lf 5167521805) (lf 963880284506996808) (lf 5167521805) (lf 5167521805)) (node (lf 4362526773) (lf 9150485882748046737466) (lf 4362526773) (lf 4362526773)) (node (lf 51133398294605) (lf 8707664918298619166728) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105535) (lf 972875381952970802) (lf 2105535) (lf 2105535))) (node (node (lf 10000416900) (lf 8855419019271705673744) (lf 10000416900) (lf 10000416900)) (node (lf 1630279) (lf 1004379691844468744) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8560054939110678544396) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 8707773038774536716358) (lf 3375405) (lf 3375405))) (node (node (lf 303139) (lf 119859653066816) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 108864469516324) (lf 1679437) (lf 1679437)) (node (lf 16175177963) (lf 7231925398996240449556) (lf 16175177963) (lf 16175177963)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 102265520603164) (lf 13221568645) (lf 13221568645)) (node (lf 102816485367955) (lf 1080981565829988380) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415255) (lf 14967046232) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131097) (lf 1098993765584617508) (lf 8121131097) (lf 8121131097))) (node (node (lf 5301739535) (lf 117660831105108) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078618) (lf 981890277923520576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 8117459179931387346952) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 13288128572) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 16107044892) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 1062954524547579912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 7969876222341210996748) (lf 15638257831) (lf 15638257831)) (node (lf 3473723) (lf 129755928952906) (lf 3473723) (lf 3473723))) (node (node (lf 15503581351) (lf 123158993305676) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849485) (lf 1004413778718703654) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7748524305053594992660) (lf 16040911023) (lf 16040911023)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 837765199141748782) (lf 11208417415) (lf 11208417415)) (node (lf 33538661834789) (lf 8265069182209072152622) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426865737) (lf 630578717038575624) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056315) (lf 8707755006783841157158) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784712) (lf 102264245534736) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516143) (lf 927851480038883400) (lf 516143) (lf 516143)) (node (lf 843877) (lf 8560280116893024223240) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1062968266563715132) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 105565196386356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147973) (lf 1004413776973873164) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 127552744914956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 134155183489116) (lf 3162439) (lf 3162439))) (node (node (lf 837765199679471754) (lf 864786790262095900) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998051014) (lf 1062954526829281322) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 8560280123490093989908) (lf 1990771) (lf 1990771)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 1597468) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 1008908577555300380) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 13154902084) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724904574675183108148) (lf 972875381952888868) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10403029131) (lf 864793393975787578) (lf 10403029131) (lf 10403029131)) (node (lf 134152566751380) (lf 1080962874132299828) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 9127100424) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754267570396) (lf 8560181056392919564330) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 14161436819) (lf 810727103401459728) (lf 14161436819) (lf 14161436819)) (node (lf 97926681079912863791333380) (lf 1008926169741606996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 6272640659568023879692) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 8560235113882099269700) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 109963645616186) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 14966489108) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 9932406804) (lf 15906726059) (lf 15906726059)) (lf 3424599))) (node (node (node (lf 872488965) (lf 14362632278) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 1080973869248479260) (lf 1974465) (lf 1974465)) (node (lf 64327672045589) (lf 1044943978019749958) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1044943972181000228) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787531) (lf 963882483530252364) (lf 112709673787531) (lf 112709673787531)) (node (lf 171528109342772) (lf 8855446063959214129210) (lf 171528109342772) (lf 171528109342772)) (node (lf 53332555767837) (lf 972852292208787464) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 118759201898546) (lf 2056383) (lf 2056383))) (node (node (lf 12080816260) (lf 11677319196) (lf 12080816260) (lf 12080816260)) (node (lf 98531217785703672605851654) (lf 860280996443275272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 97865930522636) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 127556637229126) (lf 3408175) (lf 3408175))) (node (node (lf 1368227) (lf 112163608428616) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 1564708) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676941) (lf 9932603412) (lf 15906676941) (lf 15906676941)) (lf 3342691))) (node (node (node (lf 882786900221427845) (lf 112163272884252) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 133602945163411) (lf 1080987063388209180) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 15839256684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 1062970465587003428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 9731956875) (lf 9731956875)) (node (lf 4362575931) (lf 8855401031261475225664) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 8560199052099731406856) (lf 1843297) (lf 1843297)) (node (lf 2105537) (lf 13556596796) (lf 2105537) (lf 2105537))) (node (node (lf 12550627467) (lf 102266258800686) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 105012755988492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 8707908148962381332554) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 136353267253326) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 1004421475300212774) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 115458653700116) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313))) (node (node (node (lf 1122313) (lf 927848737299611694) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 136903762043081) (lf 7969624018563054534664) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 129753513033766) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 113259361976336) (lf 9731940489) (lf 9731940489)) (node (lf 1564847) (lf 9150548940839411433544) (lf 1564847) (lf 1564847)) (node (lf 843843) (lf 81373255860236) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 1099005860212703292) (lf 3211529) (lf 3211529))) (node (node (lf 270351) (lf 12080283700) (lf 270351) (lf 270351)) (node (lf 128106595147913) (lf 1004418175020449804) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 8117513225325939146764) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 8117540285406610391122) (lf 3342663) (lf 3342663))) (node (node (lf 8633913991695749628042) (lf 819754091852234780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 882810542271004722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 765703198936973348) (lf 16577896691) (lf 16577896691)) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 918839882200645660) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1044942878508122180) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662517) (lf 118753161871396) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624270987) (lf 1008913531397734458) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 8855301946572114755638) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 8707610875103090622472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 129753781469226) (lf 1056879) (lf 1056879))) (node (node (lf 46732801187861) (lf 7527172381168909221904) (lf 46732801187861) (lf 46732801187861)) (node (lf 112713432342661) (lf 1117024657037197396) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 7969741114352389636108) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 8707836088069808390212) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 122606686879780) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 1044916484390027284) (lf 16846250155) (lf 16846250155)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1008918473160097820) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 14966931530) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 14496235556) (lf 16577781975) (lf 16577781975))) (node (node (lf 918813498284261508) (lf 113262784577614) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33539064487979) (lf 8265042170506912530496) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 107761266884616) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 9002983983354093436978) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 12885426204) (lf 14429642899) (lf 14429642899)) (node (lf 113812943986823) (lf 891817738707189768) (lf 113812943986823) (lf 113812943986823)) (node (lf 1099008067021611204) (lf 972854491232043020) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195187) (lf 8560262136579375169606) (lf 3195187) (lf 3195187))) (node (node (lf 10773348927598900822020) (lf 119860189937736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458639373) (lf 120959097602084) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 7305793440084505690132) (lf 7584210991) (lf 7584210991)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 119859854393372) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 7527082325669036064814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348821) (lf 1004421478253002834) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641238745) (lf 7969759143044550311974) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745222795) (lf 1080987066810892384) (lf 11745222795) (lf 11745222795)) (node (lf 4094124061) (lf 9150566950839874437184) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 120955406614536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 14764703804) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 113261375242286) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 860285394758287372) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 8560181039900245147660) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 129756465823826) (lf 3522881) (lf 3522881))) (node (node (lf 1908873) (lf 16107044948) (lf 1908873) (lf 1908873)) (node (lf 1062962225558880396) (lf 860285396771553322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200723048) (lf 129752305074196) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309941))) (node (node (node (lf 1188989885118226438) (lf 981891932828155950) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7852236853) (lf 837768492375031860) (lf 7852236853) (lf 7852236853)) (node (lf 136354476007638) (lf 7231790284410349322248) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250203) (lf 801734196187250730) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 963882476215369804) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9002677717688710758412) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 1319067) (lf 131953475846196) (lf 1319067) (lf 1319067)) (node (lf 128107668906121) (lf 1044957718492545036) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803273) (lf 8560262104693537964044) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 9003002015344788996178) (lf 3391821) (lf 3391821))) (node (node (lf 4093992973) (lf 927840484519739420) (lf 4093992973) (lf 4093992973)) (node (lf 102158438002440724053245970) (lf 1062954527366152242) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1062940778772611108) (lf 16577880275) (lf 16577880275)) (lf 810737552788455440))))) (node (node (node (node (node (lf 155653) (lf 918823943845543952) (lf 155653) (lf 155653)) (node (lf 7315169293) (lf 1080962874132037660) (lf 7315169293) (lf 7315169293)) (node (lf 1089990970954113218) (lf 1564732) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 945849385739436068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490004101) (lf 900827140072210486) (lf 13490004101) (lf 13490004101)) (node (lf 64325524299813) (lf 8043681235024925491252) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 8559955857719852957704) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846266589) (lf 1044928579018129450) (lf 16846266589) (lf 16846266589))) (node (node (lf 10403094675) (lf 79170474573840) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 9150593979034708475980) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9395535884) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 118760409858116) (lf 3195157) (lf 3195157))) (node (node (lf 1269903) (lf 113261912113206) (lf 1269903) (lf 1269903)) (node (lf 1044953874296258696) (lf 122605478903828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 1204363) (lf 13423108168) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 1008911876090232860) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672078421) (lf 1004413780866187334) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 945863679390810148) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 864793388674187322) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817045) (lf 8560054936911655288840) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 8707854088174666743850) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371454885892) (lf 981863889644453904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8412634141899923931268) (lf 122606687084582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 7748398199865981878284) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407))) (node (node (lf 15100813457) (lf 113262583201856) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 14965768228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722662989) (lf 7748380189865518874644) (lf 62129722662989) (lf 62129722662989)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 107214061027356) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 123151745450012) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 14094426194) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147497) (lf 972892974139195428) (lf 8121147497) (lf 8121147497))) (node (node (lf 1140973579) (lf 1008919579315667022) (lf 1140973579) (lf 1140973579)) (node (lf 138001260109995) (lf 8265069192104676802624) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 9002893888271801679880) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1044942872669356092) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 14362001436) (lf 1269787) (lf 1269787)) (node (lf 127007486173319) (lf 945860934235734024) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040927463) (lf 7453367388276404027404) (lf 16040927463) (lf 16040927463)) (node (lf 3326265) (lf 118760812511306) (lf 3326265) (lf 3326265))) (node (node (lf 10847144912192639614982) (lf 13690896460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 134155384815652) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 8560172037099036901396) (lf 16040943823) (lf 16040943823)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 3557187621) (lf 7527172397661583638574) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 1062977068226936936) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933528) (lf 7748515307749944885286) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1187857) (lf 95667175669776) (lf 1187857) (lf 1187857)) (node (lf 532543) (lf 8265060189303468556360) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 9002956938666584981512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 1098993765584617532) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 136351119769646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 891817738975625228) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 115458116829196) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260741) (lf 134154915053656) (lf 3260741) (lf 3260741))) (node (node (lf 129205167055019) (lf 131956428636256) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 909832139498405930) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 9002956945263654748180) (lf 16175177961) (lf 16175177961)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 1008895936393117712) (lf 155655) (lf 155655)) (node (lf 1351139265865875468) (lf 918836583665713180) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8929206034056095482002) (lf 134155384815676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316468) (lf 1098971775351734308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033271307) (lf 1008913531129298998) (lf 5033271307) (lf 5033271307)) (node (lf 12148162708) (lf 8265060178308352278580) (lf 12148162708) (lf 12148162708)) (node (lf 138003542139091) (lf 74770817515528) (lf 138003542139091) (lf 138003542139091)) (node (lf 16443613405) (lf 7969876238833885413418) (lf 16443613405) (lf 16443613405))) (node (node (lf 14161207443) (lf 1116971880478375952) (lf 14161207443) (lf 14161207443)) (node (lf 46734412161093) (lf 8855419053356566134862) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1044912086343516172) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 134153572876356) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 131953610063926) (lf 1564823) (lf 1564823)) (node (lf 58829174317131) (lf 891817739512496148) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 882786895388770324) (lf 16040960235) (lf 16040960235)) (lf 3342675))) (node (node (node (lf 1597587) (lf 13826023502) (lf 1597587) (lf 1597587)) (node (lf 1974447) (lf 927851479636181020) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 1004418178912763974) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1062957271447273508) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946263557) (lf 1080973872671359048) (lf 1946263557) (lf 1946263557)) (node (lf 8120623157) (lf 1008908577555513402) (lf 8120623157) (lf 8120623157)) (node (lf 51133398294557) (lf 882780298319200264) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 1098976173398392882) (lf 2056439) (lf 2056439))) (node (node (lf 12080816274) (lf 8855446040869469945872) (lf 12080816274) (lf 12080816274)) (node (lf 47834058006599) (lf 860268901815189512) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 8707628891700623392780) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 115462009143366) (lf 3391789) (lf 3391789))) (node (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 122608834625572) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726093) (lf 97866467393556) (lf 15906726093) (lf 15906726093)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 105564055535644) (lf 10000375941) (lf 10000375941)) (node (lf 133603213615283) (lf 1008926169741606940) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 14967079004) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032793) (lf 1044953867785797668) (lf 8121032793) (lf 8121032793))) (node (node (lf 5301723147) (lf 119859854393428) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998013082) (lf 1008911876090396736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827035) (lf 8560181037701221892104) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 972886377069330492) (lf 2105593) (lf 2105593))) (node (node (lf 6107389979) (lf 16643981340) (lf 6107389979) (lf 6107389979)) (node (lf 8486466154191170060422) (lf 1098983321566609416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 8117450174931155845132) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 134153975529546) (lf 3506491) (lf 3506491))) (node (node (lf 12282290311) (lf 131955086458956) (lf 12282290311) (lf 12282290311)) (node (lf 130305886871693) (lf 12819152934) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 8560181044298291658772) (lf 16040714415) (lf 16040714415)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 864786796906020910) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834773) (lf 1008901980485746734) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769417) (lf 6272523563778688778248) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 118758396592166) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 105562780467216) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1581247) (lf 981894675970031688) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 1098997064119550012) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 110514274869385) (lf 12818939916) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 129751768203276) (lf 16712016103) (lf 16712016103)) (node (lf 3211591) (lf 129757942218856) (lf 3211591) (lf 3211591))) (node (node (lf 1053944579064422562) (lf 900815587817930780) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 999912930287337614) (lf 1098983323848310826) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 9003001981259928535060) (lf 7852679251) (lf 7852679251)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 11677319203) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 1080966172666970140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 14966882372) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087123332661300) (lf 1044932977064558628) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 11476770955) (lf 927843788759089210) (lf 11476770955) (lf 11476770955)) (node (lf 16376045716) (lf 8265105214304626065460) (lf 16376045716) (lf 16376045716)) (node (lf 138003407855819) (lf 972852292208590856) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754267504860) (lf 8707755008982864412714) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 7748434236364146507923) (lf 8264952072126085890064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681115941660810297348) (lf 1080983764853276756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 747674507984289804) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 9002956971651933814852) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 112162668904506) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 1044940126843371540) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 945837291111481364) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 1974417) (lf 1117002666804314140) (lf 1974417) (lf 1974417)) (node (lf 64327135043605) (lf 1062972120894373958) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1062958370958917668) (lf 16712130743) (lf 16712130743))) (node (node (lf 112709673787525) (lf 981896882039767116) (lf 112709673787525) (lf 112709673787525)) (node (lf 171531867439156) (lf 9150593969139103825978) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332555702301) (lf 1044909887320457224) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 120958225186866) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 12080021532) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 860285394489851912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 882782497342455820) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 129755660517446) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 113263120072776) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 1826852) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 972858889278554132) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3178857))) (node (node (node (lf 1105927) (lf 113260637044764) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 1117015860944044060) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 15839518828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 1062977062656868388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731956871) (lf 1080981571400237142) (lf 9731956871) (lf 9731956871)) (node (lf 35738222026781) (lf 9150548936441364922432) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695256) (lf 8707773004689676255240) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 1098989367538040892) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 105564793733166) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 122604942032908) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 108861046964236) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 118761349382226) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707295297670) (lf 14362001492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629901) (lf 1004423674323501094) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132323242088) (lf 118757188632596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178869))) (node (node (node (lf 1188959098322862084) (lf 95668451049518) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412501) (lf 819754093865517108) (lf 64324987412501) (lf 64324987412501)) (node (lf 136904298930377) (lf 8559919828922833928200) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056379) (lf 134151559610406) (lf 2056379) (lf 2056379))) (node (node (lf 10805715085) (lf 9664364560) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 7748299120674179547148) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 108864805060676) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 117659824472116) (lf 221199) (lf 221199)) (node (lf 128107668906181) (lf 1004421473555382284) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 8707809035685718540300) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490121) (lf 8707836095766389784658) (lf 3490121) (lf 3490121))) (node (node (lf 4093992997) (lf 837768490630152220) (lf 4093992997) (lf 4093992997)) (node (lf 1728595) (lf 891817741525762098) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 91263491948580) (lf 16846332147) (lf 16846332147)) (lf 89619861569552)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 927847081589604380) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 1062957277017636932) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114405) (lf 120952453562404) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476885643) (lf 1080966176089964602) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 9150593966940080570422) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 765686707470549000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 134151828045866) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 900799095949033488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125907571875973) (lf 8855446081551400173658) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 9002983993249698086980) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 131953878499386) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 105014769303588) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1062930883167944724) (lf 15772246187) (lf 15772246187)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 16107724912) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 1117004865827602460) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 1004418179181199434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 14764703780) (lf 16577781943) (lf 16577781943))) (node (node (lf 112159850864778) (lf 963883583041880142) (lf 112159850864778) (lf 112159850864778)) (node (lf 94902964506261946789871642) (lf 8855337980866691924032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853197) (lf 7748515291257270468616) (lf 14832853197) (lf 14832853197)) (node (lf 1958079) (lf 8707908135768241799218) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 13422362652) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 1004411577682149384) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 990868890009960460) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 8707836089169320017990) (lf 3178809) (lf 3178809))) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 122610311200804) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 123156241842204) (lf 4765048839) (lf 4765048839)) (node (lf 8929061900174174208146) (lf 8264952088618760306734) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603593) (lf 1004423677276291154) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185305) (lf 8707628905994274553894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13892706443) (lf 1080987068958376032) (lf 13892706443) (lf 13892706443)) (node (lf 4362575925) (lf 8855446067257749012544) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450662432) (lf 127552476479496) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248821441) (lf 15570108476) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 11677630510) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 1004400582834143244) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044900) (lf 8707754992490189996044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 134154512400466) (lf 3547567) (lf 3547567))) (node (node (lf 15570616456) (lf 16643981396) (lf 15570616456) (lf 15570616456)) (node (lf 1062970472097464460) (lf 105014769451050) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200706664) (lf 134150351650836) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342709))) (node (node (node (lf 1188989885118226436) (lf 1008901984982138926) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3557072917) (lf 7379562419573154644020) (lf 3557072917) (lf 3557072917)) (node (lf 136354006221000) (lf 7305577260705321746440) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250171) (lf 97867943788586) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 981896874993287244) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 747674506507878412) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 111063828348996) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 136351522422836) (lf 1319063) (lf 1319063)) (node (lf 1044953874296258756) (lf 1062954524816015372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712081641) (lf 8707836057283482812428) (lf 16712081641) (lf 16712081641)) (node (lf 3359055) (lf 9003056058540317540434) (lf 3359055) (lf 3359055))) (node (node (lf 7315365931) (lf 98961684070428) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020455122562727954) (lf 1099000916571226162) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 93462515236900) (lf 16577880243) (lf 16577880243)) (lf 819744752043212816))))) (node (node (node (node (node (lf 286725) (lf 918841536031588368) (lf 286725) (lf 286725)) (node (lf 7315365901) (lf 900819985864507420) (lf 7315365901) (lf 7315365901)) (node (lf 981902380672499858) (lf 1826876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 972870983906312228) (lf 2007157) (lf 2007157))) (node (node (lf 13490069641) (lf 918841538581725238) (lf 13490069641) (lf 13490069641)) (node (lf 64325524299797) (lf 8265042163909842763828) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 8707529810309797806088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248985325) (lf 1062942977796046890) (lf 17248985325) (lf 17248985325))) (node (node (lf 12013707411) (lf 963849490866077712) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 9150666036628746534988) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 945832893064970252) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 120959433146436) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 12214501430) (lf 1564827) (lf 1564827)) (node (lf 1044953874296242312) (lf 1004393986301149204) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742795) (lf 9003056020057410568204) (lf 7315742795) (lf 7315742795)) (lf 3539279))) (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 1080969471201902620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 13289119814) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 972885277557686308) (lf 2023543) (lf 2023543))) (node (node (lf 1946296333) (lf 918844286085726280) (lf 1946296333) (lf 1946296333)) (node (lf 1107989974220062870) (lf 8265006138411358617658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332555817037) (lf 8707628889501600137224) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 8707908131370195288106) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645553156100) (lf 1116971880478834704) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1026930679425286276) (lf 122608834625599) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 7969759128750899150860) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 9003056050843736145988) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 12885590080) (lf 15101075617) (lf 15101075617)) (node (lf 8634058123378647646346) (lf 107764957872164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194637) (lf 9002758786880050085908) (lf 7584194637) (lf 7584194637)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 98966985670684) (lf 9463472261) (lf 9463472261)) (node (lf 100617462112403) (lf 131948912214044) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 14966997074) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 990907372917112868) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973575) (lf 1080977171206242382) (lf 1140973575) (lf 1140973575)) (node (lf 855786745484361882) (lf 8855365002464456196160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778327) (lf 108860778528776) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 1062957271447273532) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378251) (lf 14630469660) (lf 1946378251) (lf 1946378251)) (node (lf 8486466157489772093634) (lf 972882532000006152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 107761535320076) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 120959835799626) (lf 3359035) (lf 3359035))) (node (node (lf 12282355879) (lf 117661435084876) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1004400584578973734) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 9002893894868871446548) (lf 16040943791) (lf 16040943791)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 3557187605) (lf 7600959373956556062766) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332425) (lf 1099008064269221996) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186392) (lf 9002893904764476096550) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1224988445433233416) (lf 98965710602256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516155) (lf 8855355999663247949896) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 8560262102494514708488) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 990910671452045372) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 100067638165556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098123534344) (lf 1004411577950584844) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803303) (lf 118756651761676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 127558113624156) (lf 3293509) (lf 3293509))) (node (node (lf 129204361715851) (lf 136354475212896) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 12819185706) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 8117540251321749930004) (lf 17248952557) (lf 17248952557)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 1008913528579162128) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 927843783054671900) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 891820491177246788) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272185396) (lf 97860561813540) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 5033517067) (lf 1080971125167358006) (lf 5033517067) (lf 5033517067)) (node (lf 16376045746) (lf 8855355988668131672116) (lf 16376045746) (lf 16376045746)) (node (lf 121510733439131) (lf 882780298319003656) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058959936815324) (lf 8707746001783609655338) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12013756563) (lf 7379508356586416799760) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 8855446074954330406990) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 1062926485121433612) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 7969939303522319876164) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 136351656640566) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1004411578487455764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 891794094777729044) (lf 16846266603) (lf 16846266603)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1335380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174669969) (lf 109956800512028) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045637) (lf 1004421477447696454) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1098986069003108388) (lf 16712130803) (lf 16712130803))) (node (node (lf 5167620109) (lf 927853686511222860) (lf 5167620109) (lf 5167620109)) (node (lf 8120705079) (lf 1116994970223018042) (lf 8120705079) (lf 8120705079)) (node (lf 51133398229021) (lf 891787497708158984) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 107764085456946) (lf 2056431) (lf 2056431))) (node (node (lf 98966046916740) (lf 9150593946049359642640) (lf 98966046916740) (lf 98966046916740)) (node (lf 98531217821735768226848834) (lf 105012487553032) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 9002776796880513089548) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 118760544075846) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 131954281152576) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 111063492804644) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177957) (lf 7748434233061047418900) (lf 16175177957) (lf 16175177957)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 109962102112284) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 1080983764853276700) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 15570821224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 1062968266563715108) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301723143) (lf 123158389325908) (lf 5301723143) (lf 5301723143)) (node (lf 9224227823600260169882) (lf 1116998268757901376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 8707754990291166740488) (lf 1827031) (lf 1827031)) (node (lf 2105585) (lf 1044943972181000252) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 98967723868206) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 860268902083624972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 8560172032700990390284) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8117513259410799607882) (lf 3350935) (lf 3350935))) (node (node (lf 15503646887) (lf 136353133035596) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629957) (lf 14966636582) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 8707754996888236507156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 918829992434565166) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299827) (lf 9150593962542034059310) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709622509769) (lf 630578718649188360) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056435) (lf 120957419880486) (lf 2056435) (lf 2056435))) (node (node (lf 9731956877) (lf 109960827043856) (lf 9731956877) (lf 9731956877)) (node (lf 1564859) (lf 1008916274136907848) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 666609713080860684) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 1062970465587003452) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 112162266251316) (lf 270363) (lf 270363)) (node (lf 128107668906183) (lf 14966423564) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 134149814779916) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 134155988795496) (lf 3227975) (lf 3227975))) (node (node (lf 1053937981793255562) (lf 927837185984806940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998050958) (lf 105015306321970) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 8707908119275567382548) (lf 7852679219) (lf 7852679219)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 11677491246) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 1116994970222805020) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 1004418178778546244) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114419) (lf 1098976173398310948) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624254603) (lf 107214866645050) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 8265123228703135580212) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1044909887320260616) (lf 120410684874907) (lf 120410684874907)) (node (lf 137455329968348) (lf 118758665027626) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1220629) (lf 8855247882485865283600) (lf 1220629) (lf 1220629)) (node (lf 97926681115943859833552900) (lf 1117012562409111636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 7305658327697637818380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 8117540277710028996676) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 12482936890) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 1062954525352886292) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 972858889278357524) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 14631329882) (lf 2483101701) (lf 2483101701)) (node (lf 16174817425) (lf 112155823800348) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400632900) (lf 1098987173548294214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 13556596772) (lf 16577880279) (lf 16577880279))) (node (node (lf 79174300680324) (lf 1008918479804039244) (lf 79174300680324) (lf 79174300680324)) (node (lf 171531867521076) (lf 9150666026733141884986) (lf 171531867521076) (lf 171531867521076)) (node (lf 51132995575837) (lf 1062924286098374664) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023647) (lf 127555295051826) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 12214255644) (lf 5838921751) (lf 5838921751)) (node (lf 118211393167559) (lf 105012487749640) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 9395732492) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 134153707094086) (lf 3506479) (lf 3506479))) (node (node (lf 1466531) (lf 13422461000) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 115461539381284) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1062930883168141332) (lf 1957999) (lf 1957999)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 113262784528412) (lf 1543577607) (lf 1543577607)) (node (lf 6863008549520194945170) (lf 1117024657037197340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 16376127604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 1099005860212703268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11745239183) (lf 1008926176385433690) (lf 11745239183) (lf 11745239183)) (node (lf 4094124085) (lf 8265123235300205346880) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517664) (lf 115457848393736) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 14093533244) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698373275) (lf 109962840309806) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 1004393985764278284) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7748524300655548481548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 120960372670546) (lf 3473729) (lf 3473729))) (node (node (lf 1368201) (lf 14630469716) (lf 1368201) (lf 1368201)) (node (lf 1062970472097464516) (lf 1062972118746890278) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 120956211920916) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195253))) (node (node (node (lf 9740205138888510980100) (lf 107214061338670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094074917) (lf 7084387492795500675124) (lf 4094074917) (lf 4094074917)) (node (lf 1117015867454570696) (lf 8707493781512778776584) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846315739) (lf 9002956955159259398182) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715081) (lf 119856431841296) (lf 10805715081) (lf 10805715081)) (node (lf 11806492703664705601568) (lf 9150593976835685220424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 7969660049559096819724) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7969885260326791331908) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 119858847760436) (lf 188431) (lf 188431)) (node (lf 119310502109321) (lf 1004423672578670604) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016101) (lf 9002956940865608237068) (lf 16712016101) (lf 16712016101)) (node (lf 3162443) (lf 9002984000946279481426) (lf 3162443) (lf 3162443))) (node (node (lf 2885984269) (lf 864790088797028380) (lf 2885984269) (lf 2885984269)) (node (lf 50033618231379) (lf 12819251250) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 891803990382395428) (lf 16443662547) (lf 16443662547)) (lf 107212047613968)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 105558753935388) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 1062972120760156228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114357) (lf 127550328635428) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624369291) (lf 900825489529700416) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418967) (lf 7379562422871689527354) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029609626) (lf 7305676339897124077576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 7969939289228668715050) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 9150485859658302554128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 765688906493804556) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 8560280149878373056580) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 105015306240036) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 1098959680723779604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 16644333688) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 113255335444508) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215052822) (lf 1044946177043005514) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 15570108452) (lf 16577650871) (lf 16577650871))) (node (node (lf 112159649513604) (lf 981897979403911246) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550665754) (lf 9150485886046581620800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 7969876220142187741192) (lf 15101305037) (lf 15101305037)) (node (lf 9445859000902036996286) (lf 891820483057057852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 13690830876) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 909832137216704520) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1044912086343712780) (lf 7047274567) (lf 7047274567)) (node (lf 3211577) (lf 8560280150977884684358) (lf 3211577) (lf 3211577))) (node (node (lf 10846928735012479320070) (lf 131954818023496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59929625468941) (lf 127556167467044) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 7748515297854340235284) (lf 16175194347) (lf 16175194347)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 123158389325852) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 7600923345159537033262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 1062964973599031378) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 11140562982) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745222791) (lf 1117015865977405536) (lf 11745222791) (lf 11745222791)) (node (lf 35738221977629) (lf 9150593972437638709312) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890961569) (lf 129751499767816) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 15838576700) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 119858445107246) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745221) (lf 105012756185100) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 111060070252556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 120960775323736) (lf 3178821) (lf 3178821))) (node (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 882810541734133802) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 7969939277134040809492) (lf 132507192107241) (lf 132507192107241)) (lf 3252619))) (node (node (node (lf 9731907719) (lf 1008913530592428078) (lf 9731907719) (lf 9731907719)) (node (lf 7852171301) (lf 864790090139303988) (lf 7852171301) (lf 7852171301)) (node (lf 1117015867454570696) (lf 81372987424776) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846119099) (lf 11408998442) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 810727101253779472) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 1008918473160163404) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 801717702841630732) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 8117477227315245695044) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 105565330604086) (lf 1319055) (lf 1319055)) (node (lf 972888033719779464) (lf 1062972117002059788) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175145161) (lf 9002983962463372509196) (lf 16175145161) (lf 16175145161)) (node (lf 3408207) (lf 9003002018643323879512) (lf 3408207) (lf 3408207))) (node (node (lf 7315218445) (lf 963869282075574300) (lf 7315218445) (lf 7315218445)) (node (lf 120410953375891) (lf 107764957872188) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 882798990016725028) (lf 16846315731) (lf 16846315731)) (lf 837759150552727568))))))
set_option maxRecDepth 524288 in
private def p33228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154e2a9854b0cc11ede29b87b6a12b16ac2d78516a1270554099509180c601bc1c1508f80de15541a7508b836e19d4337825e81bf037c06d802e862b0bec18a4e6589861b2c26c4da59b4a104c21684291b7d370616a908a9b4b3694210841d1b8136966ef84351e1d102618484089b4336846d284351cc93686210841d1b414236170908b896641ca844c19905aa05240b3508788423c423c8c43508423c4a0b8c6c3098e42141fb87950f2e1fb43f487a10f22411c0b8843c8e2b1d7438a5073834241ca842c14d0cda0fdc2434e478cea0b22714ce471c4a363420d8e2889bb130c26e432780960c9a841c4cf099611da840c46908be277a83fc5c10b7e145a83ec4c30d86411c32787a50fc31f8c3f0507b8986066c25984d8a0f3085c0f650779b8e3c7420a8f149dcb37b4791841f1ef539de35286ad0d1d399e17d80430246412c18a44098c0610226d3c4cf0c760cf422a4c619b4e39dc20f8e6697332e64630841f184536e66dc8ee5083e3b22204c113081141d64d882d3133d41ce26186cb09b23fe417b5071860e167428b506f809a3f0a7e6c04f1f990b2e17782ca86530f0c194506d8212102a835c4cf099611ea834c25f005e078c0a982cca0cf1a9c2c68694a0cb13342678404a0c7154c2a786be848306c41205061882a107c65f505f86120424204505d8cea0b2a723ce471b2a105c6cc4e478862107c7234ff38d9e3fca82dc6d305f141661848408a0af14fc02d856100f23ed63dd86f58f3e1bd2398cfb50e610b3617782cca0ab0bbc33a82cca0a7167405081f09e77147c2b04f198b96171c28b44e98db613a277bc91b014e28aa6b0cd611e320d7477b4d6186c60d5c79d492f925e029c52a4d459a8a35846a683af1b0135866a28d61075a3542828c3630a3e0c526b0c3b31a8b358c6b083b91a89259e4c7897d12ce0abc4b5504f8d5a1a8c3334f21876a0ec4790504d8a4a0c5a3b3c79f0ecd1c263cf8708a0971da4385c74f0e15412608d8166a08f11a426c43ef899603641f7504585da1b740d382f8a0871b7427350418da61a5281fc5bb05d60324109503d89861b1c26d503ba0261b3435f5039860a1344267834ea06f1b7481b47398fca1ce281bc4cb034e13a281ac0d901f140ce8198f0b0a523dc2819c5230a4a3c32818c6170a2d1036089840ca05f1bcc3b0502d88b62712815c039062540a6182806901c60d3a813c1af036239f2812cf0507723d7a811c02f1f26094c15250219e0a0ef46b3501f812e0e8a80ec7ed0e61406e0c0819101f1406626184db02ca405e3d1870f8fd21c3a80ac6c7098616e41f285db1f6a1df2809c6710cde145a060c5950b9d02f605e80150181404604b83a4a00b403c78590051df9403e80783b1075e35b2807cf4b077a357a806c599074a0e8401386770a2d402e65d8cdf075e3342804c17501d1401e0a58488a00b0edc1d78d469f7b13440718fbca007025c1d350019976337c1de8c709fff3ffc78583bb1ad93ffe1dc83bf1a8d3ff66b48f69077a3c1a7fdc52f0b2216d27fcc7590f531eac3d44ff7809a3e8c0174ff58cda053415f4ff38b7e1afa7f8c4cd05de19fc35f4fef80a20c927f6c6030226096a7f5c5f30a2e18c43124fe98a4206ea7f3c54300ba0cd27f2c0771fc71c74379c7e70de53f860d5871b0ebe1ed40dd83150c161582334c6750d7d199633486a50cc93f7e370875e9fbb10cc3094fdb808e03cc05d4fd98ec61f0e3ef87c29faf0a1430946e98dd21f643094fd58c7e05041524fd3805200541934fd18a52010c21a83169f9f144c27f8fcd87a20ca27e5c42101fe04927e4c63f0282114a38bc19b02f2136438b87ed0f411c1e38f87c50e0d3f1e32886570d7d3f160278324826719cc24e412d8266005c0964fc3812a02da7e0c4cb09d13efe32a865d0d7d3ee61838fb882533e8c0944fb98b3a02841d24fb186060dd41934007800e00147dc4fa7812a085c0f74fa3820a040c0c94f9f9f4e3e7c7d180371f560c0c0188329006e14dc7204fad8e721f943ea47258a823ec42b08fad0e493e9e0728fa71f3d3ef62e683ee9f7713442e683f28d3307f4704432386060c8a34bc6970d461a627c3c1b705163e1a7dcc5ef04813ede26883ee8ee31e7c3b84fb58fda1f1a3bbc7e50eed3ece32485608ed70c0c19446e18dc21daa7d8c007000215040e14faf806600d46794fad8fca1ed27d5c3d31c813e9e01b80311f4e3e860fe8e188e8b0c0c7d046ef8dde1d12004c00900023ea629f83328f6f0f3c19446e58dca1eda3b6c6e50ed93e9e05b80951c053e9618183269f4700e401b8e228e4f1f9c3934fa18a720ca27cfc037006634127cec10702613e6e3f287249f3303b47cbc7a70dff1f3c37f4f95827604fc0174f93827a04e40174f91819203aa17bc2e505ed3e3e03f8083005d263e4c78f8f055a25fa7c7c9b1131f0ac4155898e844306cc11081ea9f1b11a422d89e29f170b5c5524f898772336a7c3c1070bf2096a756c1b3004614240ea4cc986aa0d8c1af8cc89c2f06cc283825103a9383e70b8e0e9d533aa413182771c213aa675482651c31383e7078e2104ca3ab270bc27b04c609dc70b4e0f84d209fc7074f8580ce01ac0c94cef809e3e12634cf8718d200cc01b8cee98d33e1c63c803d18d13e1e01a803b008231aa7c2c3c70651) (ReplayFast.packedGroup 6 0x12fc273514782f60be28a2cf972221450e3cb87a2a2830bdc0b487130eb144fe06580e8a27b43d418a513b8b72032c82347318e621762884c2d3221144e62fb905ea26f0a6c12d477f8f2e1dfa89ac5390c49448e2dd80c90f421e9c80e86ff0f6640fc89180e8a2671a943568694a2631b4433a8694a25f18dc35f512d871644ae2de83e2a25319e416591278bfa1afa892c5bd0425448e0ff85d8a243158488fc6e50e3944763ac87a909b9446e2cd81f2a23319f416651178ce612ec34a5115819216ec823511382920b540b45111819203a2887c1331fda4172886c59303d9442e29c8fa4a213067405590c2a20f078416051058f2610fa881c1a1217542ae85585d8a20316ec87150ff87120f8a87ec0a721e143ee0278322a1c71b2487150f98da212fc86750f7837643d63918768a1e73e5c26e50f181920784074903f21df407437e50ed8cda0e2c24450eb9f260a9a874c0d107c9439e33f84a0a17f066c05390a3217e1e9c0ba86ff01d142e62dc90b8a1cb032c1f2835d0bb5430e17b90c301d1438e86490ad0bb143860ab849ea1bf081469150dd829a19b41604d279a4e0814751471182d21c4407450db849e0a82804d00902d1436629b8320a1af430c17b50d58aaa0d32869c18501f143461c9849ea19f069427350bf833642fa866c3970145432e0ab867f093d1a6e19b83ec8bbb1ad422a45d78bba1a6c2eb50c98332431e36482f6a18b078410950c38e021d62106c2f7041a1cbc3ab50c18d960bda85fd0a3217b405c0b450bb8d960bdc7fc84daa173032c1f150b78d8e16e485585daa16b1ecc2ed50b3829205a2858c097017d42be339849ea15b1d6c3e950aba14a1372794c38b065a3ca21b3c32d06cd42a61fb8486a14f136c852c7a90fa142163be86fca0fb16f410a5079a086176a388c6ff0e2141de1d88e22a0d3428c7cb80ea8ddb1d9c37650578f5e1e82828c09901423eda826c05f00c2064a7cccf992145411e07485d920871c0c3e9503186d61152815c5c30bd1408e19b8454a033032c075500d8226180c12e41318026007c0985007836e41a27f0c5291fc13ffe02680b69ffb0bc48114ff38a6a40c238bc4c30e2d05c631481709fd311a483e4fdd86ba415a7ebc19b20313ea66d290769f4f1b0c8234f218a463f723f7c52b1fad1fb67ff8ffc8fd7131484247e9876e3c823f3c03920a11f963388ff28fc706cc83c4329860e0ca23efc4cb20851f6617d904c8f9f0bec81547cd898a401a3e2c2fd1f511eae0d58fe88f3f0c1c806479b836a3e9a109c2eb04251d760ce8f9089b7130c26d432f85fa0cba19ac2fd066907160d681c4838306b40e041c3835a070a0dfc1ad037d08561758214871f0bfc1c7421185d608420ddc1ab0375090e0d88242847f06c411f431385f60c4a188c2fb06210c5e17d831687f70c041fd433185fa0cc2199c2fd06650fe618083f88913131424443e389920f8a0bcc75d02f11d6e3ae875a8e071d7438147138f561c4a3c2c7ab0f091dd63d5879a8e031eac380474f8f561dd2008c74f00211c8e3a787228def1d3c37b46eb8f3e1baa3c5c79f0f151ece3e787cc8f071f3c3c147358f9e1cd2397c7cf0e5d1e3e3f1878e8f271f8c3c947978fd21e5a3bdc7e90ef51d263f487488e5b1fa439647af8fda1eba3cac7ed0f291df63f6877c8e8f1fb43a347b18f8a1f623a0c7c50e811de63ef87788e7f1f9c39f44f98fca13e236fc7e50dbd1e263f287888d431fbc35047af8fd61a8227cc7af09f11c663d984f88ddb1ec427c41798e3205e2008c6ed00211bae37580108dcf1b9c00846e38dc6004236fc6df0021131e028876a857b0b9c15e42bf85ce0afa160c2e70581121e2628486887b131c21e443f898e10fa1f2c4c907c90e4617f839087fb0c041fe44d98986136226ac4c309a9135e26184d6a13306d484c47b786061eda849c4cd212539960d08e649c8f0bbc723432786060c9a099c4cd026513a626584e8a0b70bb482d50678d5e419a7e6c3031f9941c60da9070a0bb0bbc82e506d861241b2851c19f2079407e183901e881b180c2065003860e400a7e8c2fb1fa13fd61738ff4a0230c1c8084fe785fa3f9a7e7c04f1f9d3fbe1818fee9f8b0c0c7e250a18a663ec2113c2f3044d0fce26883f283d706d40f541ef836a07ba0f6c1b503d933be1838cee864b0c0c1924499899a1262190c30306410ea618383a887470c1c1d143a1860e0e821f6c4d107d90fae26883ea87e313441f842a385e20a8a153c2f1054d0aa617882a8880b0c2420242cf85de0b3a164c2ef05910b1e17782c683ab06cc0ea41f1836a07c2110c0990441095e0db825684b706dc12d44078612101a1a6c3050699115e267845688ab133c22a4453899e114a150c2f105410a9617882a484bf06dc12f4259836e096212ec1b704b907ce0da81f2869f0c141a7434b860a0d2a1a3c305068d0d261828348874b0c1c1d243a7860e0e9a205c3090815113e267844e88a3133c22842f985da0be2272c4cb09c9128626684a0893b133424e449b899a126a24fc4cd093d138e26584e289c3132c27044e78996139a847c305211d41961849064a0a706d48294fc9899e3f227f6c1b71fd93f561788fd4a13f01443a2509d80860c5284dc3151b431d9c3ed4c619b42318284cc219013207ba84bc7090fb5)) (q (ReplayFast.packedGroup 6 0x48546198357008a2d1c61f83af0f9e1da439182650375409e04a81f2968f2d1c0fc8be8965b141429e901107c20cca3e2c7c5165a409a5a5c1d716712cb65968b3f83ae2d2a596d22d165a075c59f4b2d968e075c596522d871248a2915d21505e20bcc29e853f03aa018c59d52298d660bbc35e82f105e6488c282859f03aa00740f5522783ae2cea911c2ef05e607e40f6921b83ae2cca813c7c51883075c59747c58f8a309e90a8c268f8b1f145d94beb80722faa3e2cc1317da0d743e287ce97db00dc29f835d00b60bcc17687690ec21bdc37280770abe03942e882388f8b00dc3e28c5317d61eac13581f917b92fae1ae8be580b61c8437a807896d31eac1358c0a8f8b1f145a38c41076247a45be4b4785de0bcc2ce80a103e51f161de83af0f8a02540508b688f8b0bbc17981ea8e332f3490a82ef05e20bcc38c84fb0a3213f427f85330a7214dc0ea8055003a007c03181f3168e409c3e28bc318ce07e45f647c585de0bc412f82f303e61f145cf8bdb03f22fea3e2cc27189e0bf42f781b106a20bbc17981f30a7e486c37084f916ca1f145f583e10b0e0e945f2521b8e362ecc01b82730f552d9629f82fd16c9409e5e6871905e60bc427d81d500260c8a5b2c6e109f21f142c5858907c20e946204b4796962cbc596c1f916652bee88f855e8e332f345b28719168e1ae490a818d08b2115417882f30ed6004c00b8051009607545968b3b0a0e41645a2843b082a2bea5acc1d917990c960098324968f1c645e68b4706420ddc5a04b4783ae2d1a38ccb65179a488c38c8b5896b7005c3b54b598d56060417886b905e63f045ad8325002607542a5866716b231225adc073242a486a5acc9cf08c6272a38ccbcd242a1af40c882f105e60fc438c876b002600540ea850507491c665e6921506420dd4911843900e60bbc17882f30ed6004c00a80170062014402781d50a0a141c29e81f304be41645ac8b5b011a0bfc613805b1722409c6278c4517662f9c5fb80ff002214842c585f10e31488e9118b65179a0bbc17882f305da1dac1908013002e01440ea850704be271c239828d12cd48960ea80130ed5488e5b286b9179a48540c68455138d2d965b28bcca44314ac0dd51218a4244843d5521f8dd21c7a90ec52b04e606ea90dc1d907091db63b686e2a43323a415788eca42f07ac5ed4bf983da2f6a5b2d21505de1af40c882f105e61dac1908013002a005c01880510096013c0ea85050a0e14f42b781f316ca0fc41d24b6585de0bc412f8b5916b60bfc0468b911682309c1a88bb300b60bbc178825f03562d9437086df066a03fc07e843920b22fe25b2c6f1015601da5adcbe503ee2eba5accb79169e2d945ad8b6916522d4c5ac82fd036209c407e805b011e1eac375c6eb0e41485617882f32427155403781d4a3c3010413e91e0a423141400e81d4a41f1644801520d8112007405c520b8e4606ea904c6430901481e220920580ca0d32901c647085a1842900c5391f99183638f87b10c1947fe1e9876aa3fb0dd419051fb86ea47e62998320a3ef0bbc17891f58226180c12f51f380960c928f8c53306ea3f128f7c53323db013c3b550a180a242828f5c3d3064947a617782f323c5479e17782f32219425e09190970c2147962fc8258a3c702540f551e182461c1c3d551df8a6e0f3c19051dd86ba14fc02d8334a3b714e419351d98082475e09191d58e0e06ea8e9c3550a7e3cea8e8c5e9239f0bcc1768238a39b110482f51cb88820dbc8e4c5490699471e084812ea38b14e48e1c377064d4706024853906ee3e928dfc7b10e3d46ee1bc91baa37b17bc30851bb8a660c9a8dcc5f720d946de2dd85d8a36b1b24861c19d218546ce20084569e9f0fdc1c584ab1e9d449e3009126a36314e47e251af8db6433a895c0d1225546b601b852b04fe46ae03c91a99fc606ea8d3c1570cfe12728d2c6d70cc5468e06980d5005d452636891488fbf069c3ef51a187163d1a8cfc1a51f8146763659198a337067c89f5199833e13728cbc7490d4146562968314a327043401751919f2600bc12382a4a31f16e42ec4ff7812a06d47fb51878336052c25490bda17a13624efc9e7137a11944ef5183a306277423389c09ea33d448c3518d88da253267bc15f02c233da8c5c141032546260a08456a30f26e423189c09ea311b423089e29dff35143f48eff077a3d42086c111021a064a8c2c4631289460e2368469136d453e07085c3229d44de70b9136a303071c113515983de17148ac517f8b9a038c1f850cd81ba433286ec2d303c243728bec58303b945ee028812ea2f30b0417b87490ea5459604a872a8e5f4594189472b8b2607ba105c5bb05a60784105872b0e5e40743ab821302e6431a860c1a1218145de2fc8624a2eb052c2569048a2a70e6c0ab9153059940260cb87010e2640228b9cf9701d144ee363819f227545c602380b6a2df01640e2516d809202228b5c139054145a63c187a6a2cf041c12b5105828211521cdc39b02aa127a823c0a7208d1e068828780890f052c24346e78ef21b9a8b2c56122c71b943b05161814207ba8afc04f0f6d44a61779128a2bb012c191515b85c245028acc59d1f6d434633990d0a2af0124097515589fa1434312515383de07ac2ce90e0a2a31e4c3d2514f86760fc28a6c1df0599452e2988624a293) (ReplayFast.packedGroup 6 0xbc4130828904b217e462b458985f600240d6871b0e421e2427c876707fa16242c583170906319c62183ab241d18261e6920e865f0bbc1798593204d00265d98bcd0012011401b8b3f169500265e6832f16d218245d98b590a4200241d58c5317ee2f9c91381f704c22db43d583d303ae1c846098b410ece0d8c1894b6997662f340fc832f17cd18265d98bcd065e18245b681f717cd18265d98609179a0cbc00483d318a607e45f34b3f976600245e68b69177e0f4c1e39229167d2da65e6832f176607dc90d4b478c9a1582304cbcd03ae2eec6098bcd17662d64290800907564854304831316821da43918bcd065e2eec5d98b590a4248545f687ab17c62d1c0fc8b68977f2f340eb8b2897772f340eb8bb3006e2d025accb59189d2ede35e86ab23a12ebe29f855e975717dc82c4ba78a623ec25c1c1bb21ea0c4a004cbcd03b2002259dc50d03e52ce632d8582965b40bc18a47c584fe06ea38cc0390ed21bdc03c460986aa0d8c59d432f85de0bc417981ed242207aa004c71900120cbc290851f174d0cbe60d852d177d00260048c4e80c7187c3304009979a1c6400487c50c122d1c1978b2d05f601140dd87210e3a1d9c37280630fce10743039215167214fc61591f7051d2ce61b186491e75018e3048b47001201140dd871d0dca0bc4179922b1672018c0ea84fb0a0a2e0c2e885b49673181c90a8b3b17b62cd2596cbcd0e322ce459681ba96732f3490a8719181e14fc38e86e516722e0e324855c96731c743728bcd242a1c64607853f05e20bcc2e886490ac20d7459c8063071a07525a4c29503620a3a197cbcd0e3248545a48bcd0e3200243048b47065e1ef439181bb008a479c5a9cbdf03ea2ffa197cbcd0e3248541978c0f0a7e157c5e687190012182461085350ba22ffc2da8593165f07d45ef4b2d806e2d2a197cbcd0e3200243049215065e479c5f181f518050e3627d85050b690cbe5e687190c122d1c004804503761c8437a8bf303ae2d020d8c2ef05e2061e083825e801348545d38bbf17560d5400487730dee075c597803917e500263048ba7168e2efc90a8bab06aa0cbc5c18043184e1da438586f700122eec2188bbb17060bbc17882f3030e07542838ba302be2fe40924187a42a2eac0318186801318240d88609174e2fd45df8009242a0e345d5432f8c122e9c5fa8bbf001248545d5832f17761a34596432fa42a2eac1978b2d97860e3632491d2865f0cbc90a8bab06aa0e343b486f703ae061e5f98b2e801348545d58bbf06aa1ed43dd86e10ece309c5c1818717760e345e1842f062a0c4401f8009075a2d4c1f08baf0b2240421c6d21517560bc41798ead036614d419783150626105c1d683bb176e2ebc5a985f70212164404b804d0a2e00bc02a8b2c865f00e46204187a42a2eac5df83550f761d9c6138b830f6a061c0d8c68d1785061e370921517560d5429f82fb0d66061c17882f303621f9c18a8311165e000401f800900c60cd45a981d50872141c596864920be2ebc250838b162d06c637082fb083a2edc8fb8109173e06c42f784f9065e0c4c018812a865f48545d582f105e630cc0ea850720be41b421c848b065e0e345d74c338b0a015400e833307c20e341d28bae984f010c18a843508622f0c3468bba97f303ec07e825f173d2fd6321921517562efc62080391fb92fbe24584048f8b18243e28b47242a075c5d58ba7177e0d541c0896c97d70d5c8d64be98d561ae43304b35808a2cd40dd4bdb8c922d325cec64912f92e3602091aa8f8b18245a38b9d0f8a2fac5c68bdb23ce2fa25edcbdb18112e3602282f105da06ec38e86e5171a474a5f5c7c5168e48548f38be3242a300c5edc2ef057625a25ced215181e306c5a5853f05e20bb401b835d03761c743728561171b190c4b34b4784c2489c5a38b9f04c62e8a5a3c26104ca1f1691391e717b607d45f746098f8a182413f8bb28c131f1490a8609181e306c5d3853f03ae2ce41ae803703761c743728fb28ddb447c2ae46098f8a1bb46138b470c122f0402281bb0c922cd638e86e523a518265a3860917651bb63e28c4f242a1bb45d58bf5008a47dc61585ed083a487c0dd46ed86aa2cd48fb86ed1782317c022841d16cb44f40dd46eda3ee0d5429f82fb05de0bc41798609176e17b420e8b6503aa1414283825f004a041c0f98b83173a010c0d785890dda0c525b2c35505f60bbc17882f300aa007400f806304be2cbc28687e703e61d7c5ce81af16c9182602281ab06aa14fc17d81bb1fc21c8438e87670dca0c5418991d30abe18242d184f88f8b485417782f10f8a313c6198bf904c22cd45c6801f00c6097c2fc8c21186e2d345e1803917d606ea5c6cbf904c22cd45c68c3e97e7016c03c4b8d85de0bc417981d50a0e097c08391f704c248549118bf3175630ac90b8b8ca4472f0462f8b97242f01143d5841f22792fce17782f105e60754283825f020e03ec28291f704c22fcc5db8b8317f7107c7334bf3808a1eac5f59222966b48545f98bf5173e011459a87aa97f30bbc1799227173e2fec90b850503f22fe259acbeb03ae2cd290bc2ef05e20bcc0ea801d03f2485a913c2ef05e20bcc632c25904ae141c00f81d4987f2e9c60e820317fd30ce90a8b499692303c1ae8b4a969348541aa8363244d1f163e28c1b168f2efc63281d71692))) (q (q (ReplayFast.packedGroup 6 0xc543468c3d082e31328d5c03700b246aa90dc97908c625d262ecb932416317490d8b6298bb475c60a4c3d98ba0eb461e521f8f7a2d8a90dcb932416475c5b751eb8a6e013c8f55217809e3e9290ac4cd09a20f1c80f521186b20d5460c4f99833e3e6261cc025002a04aa61ac0331fb930c62f686109493133c26885410a7e29225ebc3630f9d292661a908f17ad1c661b18718924f29240538926975b15042af4b9b8b2607c25c7c35108f12e1e2a0853f1736423c5d64b19899e13442a0853f170e423c5c74b17962e2c642548a48985f28f42548b04984b132c26784789797133c26885410a7e2f2c8478c2496ef133c2688b76982343cc0754bc9899e13442a0853f1792423c6084bd3899e13445e9908f185d2f6626784d117b2423c61c4bd5899e13442a0853f17aa423c618520f8996133425684b31601483685285d8a4172ed41008c06969f12145a752038bf2041c145825c866701742a18332a3ff013c29b91fea3ef019481c51d787a6427a8eac3cf23a314dc263518987620c5a8b3c017080d4506050859d075144f62fc825ca24b007405b40cf899a13441d183a1002a13f43b540cd819a033c36f4b81899613345c050f7899e13347d950b5803a0ea27c1c01507513ab615282a70492317e0e785169703275c4ec84a912852dee068912496ef0dc46334b7583362dce5a884da96d71b1c8518b51a14a176a595d0b50ead1ef65bd87bd16ea19343de8b7516a22dcc5c08b7b1656147c62f87bb0ece0c441d58e1516d61a345bb4b738822434c5b94b818f7a2dd45bd8b810852191c595851f18be1eec3b38ead06292d465bd87bd16a2010c595851f16ea10ac18a87610dca317c3268b748f7b2dec595851f0f7a2d4402190f71f051ef63de812ca1a7133c26690d28f7b3ab43de4f839f060c523dec26116f6147c835864318be1ef49058b54a1ef10d420f8b8116e643562fb9064a1a7042420350278c8611ea7f0c3150dd31ba43b24fb3861210327d8c28903753e0e3b086e518be2d9e321906a96af2d9c8478b569d5b01145aa4e15899a13446bdc59107412cae26784d106a20d8c1aa8b2b16ce319e032834898bf147c26784d123a62d9c8478b570a8215841a88363069201945954b6b875a0eec5b54c4f8cfe055c1664c4380de4352620c6d50ccd19a63678668987f458c2af4c3782f6434a619c51d240530ae02e81c2984f15241a54c05980a0d2a18ec04b00a20c7463f4b4b8d6a17a218ec31d00962d2c6494c218ce6126260ec7090fb6184a5a5c0311695306e2c985b496972d2c1449220981f085c3954b4b8a560a245a54c038b220e9218fc59d074d0c760258ce08023013c02580510a7214dc18f831d0a6600446018c0f084235ba607cc030842390c6018421040a3dc2602c3e102450fee240863308f1004600883fb18072e446794bff8a8201640e14b919bb608146c9451984e636b2091c08d0b0e048a1fdc03107f60a0407f851917221f6a28cc5190bda162a5fcc6750d211e3629f835d0ac10fee72180ff23c1048e1db838e802313fc27d8031002e004c6ec81231ede00447c08e4d040a35ea008c4fd0a3213ec0188bf91caa33b46c282890f1a17b407f8031002a004c1fd83fd0872120c1a683a71e823d4c02d808d00212fe65fc8d6a8f1b482c3c64011851206ac2f680ff06021b7c00887d50f1a2fd25fcc2051c7d2fd61fd861108722fb6321847c824711641fa8bed069a10e47e48bf917ea048c7c14bf98246361a5fac123040a395a091c0ff0bda0fec3c6870b0246098413a828904b638525f6cbed1ab638cc1028f4097db26dc1ad8ced192e081463a4be78c461a425f1c63f23112f7e00e83a497b70a2c8bb4bcd8bee122c8364bc38d96136a5dfc52d172f01140dd4b95833245025b8c5ef0c252d86296804521ed2d4e8ea8124969f04042f883fc94e330145d981b114e129ce14c82b494e30a345fb800905de0bc4176826b053229c41698a72968b0134594c10902550cbe24283fc836306c45d942fb86c6399a0d8c1b10a5a149c5b08c1d065e2d4a0d8d1f705f606c4609804516522d145b88b4f01fe107c13e91d697231c240914b45968a47dc5c8841f18892e46022827d03761c843b3831717130eac05e4b79808e48325a6c017004a02e25a2cb9517121fbc1018b96965306c45c8800901ca304c02282fb23ee09f40dd87210e121bd45978b2916f22d3420f80f316892d36004804501ca09f40dd87210dea2cbc3b38317075603cc17782f1169a17e412f8bbb802e009405f4b79a3ee10d40798b4501fe048a594c009008a039413e81bb0e421bd45978b7903b62ca25a5c5ed0842487a597c05900e91fbe17982ed0bca08e20d8c1b10a1a1fbc5b08bff16962cba3f7c2f105de459c13080450fde2da690587dc96b30abc4a84b4b85de0bcc8134b3f801206f40ee47ef85e206c42f58f87167e315c3f78c04967f0bc47c391f7188a107462b47e780b201e217dd1f705de0bc4609804505f63e1c0d891670bd609843d5871f0f62311462b841d0b17192430842fb9722304c02291f70b161eac38f87b105f610d462285898bda184a17dcb6d05f647a45f342fb808a1eac8fb8c450e421d9c17d80090a820bbc17880ff083e0c5c3f383ab0b12097c00b8025017203cc5a045898bd617e42c4458b85de) (ReplayFast.packedGroup 6 0x3ff62898ffca1ef18dc87b458b8a3a162a5abc4a516ad2c6628f8b18966b147c59a4b8d84fa2e3289bc06b226d444e33f915282e3118c0b84e678852444a603c5451ccd2ff66038bfc97a3066c5e84bc9a1022f225dcc19f1771483e07991708f8701043e15189807e4622197c41b065d103628f840c8cd30bbc334512d81a244b2876c14d21d947060ce9110a177067c85d4fa789863e9a631c52d238104f609e8c62a4170b8486451f7896e483a8d9c6372365434625e90d0a383011418951878a7e15047344bd78a3e2f5a858c04f078e42c28adc36108560c52889c52906c20c52882c48b074d43de28a85131f2a00bc19f8454a1cb0e5c06e83ec972f147c5cb50d38c7e4412841c5450a8e1afa539c26514e541962998fc4a073136c8b483e4a04f01b41a44fb18b2a0ea2733c58d0a5e145a709c54d069531a6034819298c70734153426b98c636c41358d9698c70a0c1368e1298b7316c6318c0706ba3c22631cbfd1975316e62c8bfd197131666038ef4985b0d547184c239e6e0d547b74c1998e2305e66f82051925146628c827105123ae228cc5191bb9301e1b183571e652ff666e8355198d2f66893825c97ab134406c819297a706cc182855520252f4625484d8906720cc41a8516979f06640ce88e2979724ec4d3811b12d52f267c689e6978f16e406587590eae1c043c287b321ca03aa5dec5c50a2d2ee6064917321452ec60cd86cb22b52e7606585b907c91b760d386dd09c9124e04f8493074d2e6604a81f0971f1a9c357868e96cb1b3432f4b5b8cea0914165818305412d5e22d87eb2286135a5aac19b02d12d4e0cc911296230abc4f34af3880e13fc5ad44f58bde0902206c35521390e0e598838321aa2d4c27a92010819292629c91ec881b4854626840d188e121461d440d988e133c266843b081e2c42197c0ff065d0e0e27a832b0ab229242068b9321a62f3c57981d707052bce35b85590d52199c9088c4b099e1934579843b188d103620681d7179d2d4e5248c4a881b292427a832b0ab20e0c2069211136d2d3e07f91d8967b01045a94a499492305427a8b3d06ba2d3c20684f317692d3e27a8b3d06ba15645a78c55176a080c6034b3da38a2d0a598d20b16dd2c963619186949313d45248b24964f025410b81ea964b2ed41aa851f00ae011418a87610dca2d9c2b04a49881a2e4c835870b8c3e04b2206ca4904fa103486a8a490a4213d426584cf0e1610ac20f8b2518b51c2e3858c14881b29243858117099e13345938c230512108460b8309081a308c35486b70ab20a4c3308b9c964f2924290870b022e13d426584cf099a10d42158b9918c60c242068bfd04e22c968138b3494931c2c2ac8a49164a308c2168bb118312c9621a842b1762318a524ca4921aa2ee2524c70b083e2ea24e8c6431fb91c2e38584ff20ca14e4623842118b11c2e38591c3189610b420a8c4721aa3162385c4f50e163f345a1811718d22ed41ae852117e61bcc38e87c384fa06ea385c7c30e1631323e1d0d5189a10cc62c47bd806a2fca385c41b188d13d626884cf179e423c61444f38a4209f48f0800d17190bee57d81ba823f01047d840cd8842184202bc53d0a8214fc02b8a4923ee2cf202bc0570f7a116435486b70ab2199c32689dc80af14fc2a082fb031e133c35b84d1164e2f6402b8b9316aa099459e908f054e3e1c5e340578a7e15045938bd917a62c945e4836300721f0c27584f309ea132c26684d121aa41ac5c78643083e03fc18a89d913a2275c3af87690ec2033438586f70dca047c03c8565029612a402b86c70e2d2c9629e8b2516792c9e17d827f16a92c9626784d106d20d1a3e1c4cf09a22c9c8478b248e0b1bcc38247638ec61f0c2d447bd8a7e15043de8bd921aa2cc45c7841117911ef629f8541082610b43de8b8e966314fc2a090d5171e103c9058bd524022d5a58cc04506be2d923ded0d317250bee17d853f0a822f4c35b85590d52199c32684cb13ce133c4f1845b13b90bee2a0853f09d6132c2678b3121ee2c6452487bd171e11e490f80ff083e0bea5c7c4cf09a22f448478c2c8f7b1ef45c94b19966243dc29f8b77185a1ef458c8bcb177a13ac26584cf0ab2399c5e490390e421d9c5c78314a0732ef427581bb16a9399e1bb86a90d6e47143309082979714fc2a0841f08422f248e28bd8977b01045aa4b318f7a2c645988b3d8a7e30a2598c54109d614f426784cd09a2423c1a39039178e0d441b4801f01fa2f24733841f080e2f42524c4cf09a22cf48478b308f7b150429f8559022e2d549058b570996133c5de847906a21ef45248bcb008a00dc5e4836923822cf25e5c3510a7e13ac0dd87210ece2f2c90fcbc906d230a25e5c4eb099a134418983ab075e407c5e54bbd8ab22ec635484cb099e1adc330847a96af133c2688b56970f3e6c3784b5d808a2d925aac4cf09a22e1a5a7cb932416314426690d316ba2ee45aa860923ae1a345d88ba9177a147c1d6841706221d7c3c48b4f243e2e82910c09503dd487e5c98f872406482c5aa86b1031e062435b82a7059a31762c9879a96bb2d743de8b932416487c0268261025e041c5f8c26504ee2fc25aec7bd1726482c02891d716b930f637b877296bb09840978265020e2d723decc510a422e4c869920b099a317402287bd0376182439087670626)) (q (ReplayFast.packedGroup 6 0x128c157829526c6045c96f936505c20bdc3ac8713211205ac0578994a6cb24f49b28948963310a458c5365a4fe252a9b1c981131649fc4c6536187024c7c1c352ed852a0774147804d05364bb405f535d846a08ac2c681a521f216d4979862301b24d7c9ae9034a6bf020c95a8294a6bb4b6414a535b8d9217629acc30506060dfa9a5d311033225225a9d26b04bd2ac60cc894c94832d4c4cf4a178eea1c4c5588a41142e28f48768a5095632ac40b453298d5e1a9c97b93070d2149b60419328953b2c4454e4f0188b24d2a77fca5516a62ad26a2c54d24d91fa66a28eff0fd20efc1dd8f00a6af278c65f53558716357a9a9d00d17c54d4602e81c4a69f369c28b534d866e115a9a5d2a913bd4d2625584c8a68f0fdc6ef5345850637727b0cf650c923d829a1c12b05194d060d084dca65b12d4996533fa4d600ba99ec11308154cee25d868ea673239c47682b111f94cde7868f3706ae338296ec24525ba0b2a99ac0470111486690c88fca66705ec2734343868601c2794c17d054d18161248604906b20b44158827106a3ca441b533186aa2eba997c93b055e24da996c14916a94cae41182af10394ca67c986bd0d761ad41549329032549ae35e86bb021649aa92cc15324b14ca60db810f1f1d4c9e28585110b9d4b0e18292c2a64b14dc1c049e193d2279423189e0a64711041c053218a9a0d3a98fc33708f54c762fc825aa5870c1c961931b81b20fb298bc2eb25f93cbe66c8f2f00b64c5a98cc98d055e26ba98bccd91ec638ec6ea93158a4e2e32989ccd91e5e0d747b053118342066c49d5251827a4642659cee91d860d8c65949b9936e26e422f89c093c749444ee845d13c54c3e2cb81f2a61b336478283571e5d2bb625484b315d92b5e2568ad6a617336478283631ec14c2686989dea60f14c495d53058a664aea981c54d068d4bce27d92f2a603008400e8013039a3e4c0384bd582b22f527a8c06f1c25277e7a889dea5ff04f47fe52a9a55e4aa297ec62909914bee158896ca5f3147c91a52f78a5e4aea97ac6bd0d5e1aec353908325764bce27e85ce9563052c0a48ab0a5e3149491a51938d7a1aec35a807108ae0c248c952c38a124b0a972c6bd0d5e1aec35392e4a5df16541d24f3f9e7e0d5c78f52ed8d7a1aec975c0930122064a21fc04f016d05de314832d02ee10fa974c59703dd4b9e04e81928ba7169c25885d3214a4a02972d06303a904de23181370e2d4b8e23189d4a5c3252408d8978a5bf091482e92dd83060a9280bd01721654b6e009801d017d4b6602692d7817e00940955057803a0d2a261c4c320ae2f4238bc4a902961c5a96ac59703d945862cb9160a5a701840a152d186ee0f5a8bac2df22e945a619684dd22d243a2967c02106954b3662784c08d43141c28685ce89931324876866d0d414846164921105954b2e0a981eea59316c434752c7830604ca962c6bd0d5e1aec35386b5257e0a9c8c890632587143c2e752c188ea467a95fc1b3036e0a8a95ec59724411e5e35786a70d211a863cb86a0a57715142c152b98b1a16d25dec5c917794ade00d8029017d4ad635e86bb1f4604aa958c1c725614ace026812aa563092415152af86120c1422752ad836e0c243018516a557092415252a99f2a1152953c5f70c494a960578b52a54712f424f4b5596aa135a946c455251a113a950c09903dd4a7e82c84a0a53b3d8478283551e5d1dfe876877f22590f960688137065a18b41f243c1861a0f0294dc6c309b9405e80b84d6a53309147ea52979d320d8c7455295834e452221ec1370879146628c8e431b2609d47084b55a02e2d52949c05b23ba30f661e8076a52335ac3248d6ea51f31c46b583631a8d1e0635386b50cc11dc63b88c2a87cb1e041f2474fa51238fa1b3c6c10ab611942e9874f06cd4a3609d840aa5173a441aa8e8a9847308c7865289985a388a943c24520b91b8e37986e2a50b110425050b383360b6c8595283893e12640a89058a4f3156c0d09278960f12d458352818d8e135293fc55b24f149f625d849ea4f7423c1c0417782ee0f9265fcd61197d46a66498e2306c638fa03ad1a900e949e6236926ea4ef14fc8905275808a0c5a92fd25f19bd49ce7d18142a4e30b0c0c9526f8d8e48b426e526d866e173a935c10f032549a606c8093012e2f5492183eca4cf055c0a7840aa4cb0504153526388e2199a930c01f01111d3e3a787d0a4bf3c2c1ab8f349857150c615525d9d163a441ab8ca0a4b70d6c799416d821a102a0b5c16b02de05b25f3c6af0d4e2f9a92cc14f1f1d495e47e88e7055a23a292ac97b13d20ab44c652539caa32641b18e2ca4a3119423589d4a49f0f441914b1b99922c6a926c4bd0d1d492e66489e8a493055c1675247a05e01f291ec0592469339e649923d1c4533264f2846913b532fe6738cc9197d491682c849ca48701b4224834ca4831abc35384bf0d1d449600991248ee31ca43b88fe6a47f0d4c7185229802a48a291ec3571c6148ee35386b50c4215dc3304c8f806a323a82bc66d20ad48e601280b6a46f071c1535235807248d21b9c37300ca309a91ac077246740bc3e7523187964042917c7e10f9548b63d387b30ba548ae04a80baa45300740445227808e02ea911c0650695487e2f780fd048530fe61f8312a42b03f427a5211813a07ba8a9c22303d9) (q (ReplayFast.packedGroup 6 0x5ac6598be706413cbe2ad85da9967281c778816b046208ac24085c50d6a2c1c3cb86230c364d847568bbd1966206c83a4ef1834a03e2503c235045605ac5038ef125e63f1496d92d925ea384c62d8a6109023cba778c2351de2188c30d930705d62ef2778c16b0f2d3b464d0846d135936de56185a715c12f569a5936b0d8a0bda588cb111315281e11592bd01ea08d4118816b01ca1a9c35a919f09ce4b6423e84bb08724b6c3cb86230c3646c4983816d17aa384c62d845717c6060c82a89a1137e281c4d985a71d8e32dc6db8ed11de2010c9494a07a0ea0abc1708a0697ab17149b08bd482db1af435d816c9b87066449e4bd58d7a17142e4900324d20fb405f9243002e2f52568d32b10812b166f0841d1b852af602d92f894c714b491e4a61a30626f44ec846b13cd264697689ac8f930abc4c1477b8ef61f224bfd2810bab42942eb4367820e04aa175c1b303b90af62a7851684172b745308ade82d7405c2d990f9045608d4961816b046216342d085b70d6a0af496f8c5f1d5a4afc9bc81ed02fa062c9b6807303ae020c04381db24da4d7410583971362277c17593110d8642ac5318abd15a645a456342eb95ba2aec568836715890af680b90f9045608d4961816b04620bac9af8581135a16342d985450b9e4d842ac85a10b6e25544d889af127625fc4c886c30292078416d82bd0ba94d869659081036e2ef29afc5590b421a9c2db86b525ee187c331845924764c4493789aea4ff0b6c73f523ba1f226b215ec5b70f8e40743a3821105320af2840c24d25950bae0b58231041626c42c6822b046a405c2d9923b010e4b0c840816b046249fc17592ed88d2269a175c6c30b1a43e41059367078a4d9435783d3186e127c2db8955127625fc4c889ab05d618ac261527fa02e43e40b58231135948ee105816b046226c480b90f9046a05ac11885a10b6e49fa80bc58d046a16d491d816b045608c42d085b725da4df404385a10b1a16d429785b726fa14dc9b34ac19582289c9b08aa9015e405a530ca6115762a9c2ad81e11d314bb69bb858d046a16d4297862304564bcc0d2935f25da40d29bbc58d046a16d42978537045605ac118935f26ed4df693f89b0a6f71b1c855527f935a4c4493f535f81ee08ac11a92f301b2188c9af537783ba4b94037838118b626829b9c84d177a2872996c93b134626b44c8819b26594d8656084b5144d4cb6057932ca4ff26bc93f89a090370abc40d535d9d5a49440c180a2a23b06847fcc6cb09ba3fe48604ab38d8a27942ec87d30eb60bdc1708948953b0b84417c2d3142508261ea80f882d708d49ae82310b4216dc35a882f156605ac2ac858126d61d5c3d989e90d9217520b5c58d045608d45598087105e4d741058209046208ac11a935d02d620bc55980870d6a163496185b326f22a74365820b26d61d643d4934b09b9420635e86af0d761a9c965824d036e145c83181dc953b2a74105c6a70d6a018a104c459070a35145e489dc815b29bc5918a55156a1b242ea81e10416084410480ad178715048904ab39566116411a86a70d6a2f0c97b90238c3e198a5e1c6b5046a2acc22c882f26ba08c42d086a70b6e199c9b587570f66460c9b04ab3905e08c49ae934b045608d42d086a70d6a2acc0ed8bc30cc2408c9b586cb2239408e35386b50cc2408a559c23126ba4d2c115823525861abc353908125ee187c5598692a6c71b242ea9101a15a431a559c5590b4216dc251828f052a06dc08b8c07049a2acc3658e6520e61e9c3d985d505c2252a559c94905c22acc36489e495670bdc3ac87570e261ecc84485d51565420635a858d045608d4961816b0b664de4417823126ba42042d086af0d4e1a4c5e1d34b0d6a187c9b587590f522f0c811ca5505c2408a840c6a70d6a128c346866126d61d643d48e651539408e5378b2322022952417c6b50b1a08ac11a92c302d616cc9b1808726f24dcc9ae86af0d4e20bc2ac85450b9e4ddc22c86c50b4216dc35a83d519922c1c2ea90230fa642043ad920b128520be22c86430b66163435786a726ca0e14349854d1a8a186c840882f0a2d4de675692bf26da2c1a9b9c23126ba4dca9bbc6930c36301c9bac019005606dc9a15373a6e20abc997908d130d4dc64c5936f8c862c429b3c381070e351423d53658d1a0f3c9b28386a5c74b8c4ec53658b1a1abc3538693079e11ec6a28380a6c71b14118935d269608d42d085b726c60bdc1709364a6c7190c11a86c526ba16842db87570f664d9c3ac87a90c8608d497b86c504624d749a5816b0b6608ac961858d0d6a4d8c96f92bf03da317c23f8ead030605f40c5813926da03e49b48f8f0492028c5de83c518ce137494e89bca6db02cc05a8f929d5b4afc7564c5fa57e050493292ab18bd4d8e2db85a1046a4d74118934b055e4d8a965ce4725964172583c17d031603e20b5c58d046a16d491d935d046216842db86b5269605ac583936a97871b2c26e4b078eae1ecc5e193610d9617645838a56a6d74d2c9b592df20ea43048638b22a6d7253454e82e121812f0e3ac87570f521ecc5e19361a6b62c8a0b5d35d045608d42c685b525e614bc29b923b02d6021c9b0416ba6ba08d42c685b50b4205aa9b4c2a5054605f40eb80f8a6cf33248c185d50ab626f20b5c6c504624d2c31182350d5e1a9c2db86b50d26) (ReplayFast.packedGroup 6 0x28f66e78e35142f14845c64a159bde33b47a98f411d4e3af472a804105fe023c3de81af01fa1b8a505c47b264e4ad4240833f005e49ac14649f1948228924f5c0ad01de05ac35786a7066e0fb41e5869493c7149401c87cf25e21da402d80590e4606ec6fb49b980b60164734489b85aa226a29dc6230a750b961728a1905b62a7a4ccc9e3137126469a58a4e905f1abc353869117ce186c5de40ad82d602b435386af0f1f187c34846eb8d922cac86443f589522bf2172c2e105a6282a056c23504564b0c35780ad030a08ac06992e9059a08d4077823102d60b941fa86eb1586286c550899105b64cb2375c9af0b6e45a45278a25144e29b43a543f5815a034c077822b25d205ac2e983f51331174e35786a70d290fd6056823105ca4d2c0c280d301de1abc11592e9059a08d42db84a307ea05ac3c743f587ea1b242d3882f0bb10fd6768910314a50b96056818502fe062c06980d501b203c407783f50d5e08ac97482cd046a4bcc35092ef046205ac13086a7233e11bc273927d2642101425182e5142a174c4d186a1080a4bcc80283750ed6131c01889af015e169c63b8d2d1a1e35d46b18d5d1b0a33e402d81af0f560c0407f808f0dd5174e51386c113d50b962db89990f1e174c1728a5687eb08ac11a92f325de08c40b592f51c260fd44f88af51342120498949f18d5e12045308321197e26f485284a3093e1fa45768a2a87eb384c11582350d424bbc35786a70d6a467c93e847d08ae102c00b92f5258a27c2056c235046205ac0568083010e03cc52583f5064612042db8af526fa40844d143f58902298450b86af0d4e16dc34a84a31db24d2c83a8ed107ea0b8451e4a1794c2120435a92df142e3b62525c0ad01ee021c04181d702d61a9c35a919f256a11f49328a4b0d5e1a9c348828d0c362d4a525c6b5015a075c0b580870d4e467c23e926501ee020c95a832301e608c4357828d036e49ac92c8f8f059a028452590051345292e80287c9139d285e170874da65e25323a5c6c7202d1cd63a5873516f502b635786a702d61a445f386950e9a08d411582310982292c0568a1714db26444d84a17949e16dc50b8adf15c236dc9bd4a17935e1b044d185b7142e293e98889ac942f285c2d38edf2156290616d8aa6942f405c51240ad845608d435786a702d61a445f386950e9a130452584a304621ad4056936b0eb225343898a41015e273a056ca170e9a08ac11a86af0d4e05ac3488be70d2a13045258a4f015920be3e887d30f521d6c26d90c7241620ba527c235199208ac96a85d3133324fc3c7c2e10ea710dc396cd37040a38622e9c5a7086f35b476f81fb1d3502b611a874d02d608ac0568a170d4e1abc34a869117ce130452592d50417359c74b81f71c7502b650b874d0d5e1a9c0b5869117ce1a5430d820b08f6293c05643f58b4e1b148558ab2815b08c4115823506a21a9c0b586af0d2a128c3488be70982292c22c80ad01ca2c1c61b83f4815b09842db86b526d641d43a887530eae41cc80e872d0f662c1459185a701590fd635786a70d2211ec21c845926962f9c34a84c11496128c30383510b6e1ad44cc8ab106160da43b5845700620fd42e982e120e62f543aa87510f1e407421b8b0b155a2b0453645d38d8a174c55b89492156081c8394ab798e24a4c6aa4ab188b211ec5588ab705c241cc9b84ab78d5e1ad49328c5f03b216549428380956326642db85d3147a15649b385952009293e35a85c5177a0cdc583802707da441422b4a4b8c361af435786bb0d4e1ad462792df036a4ba42cb8bbd003a173c972908303b9285e35786a702d61a4434a874d0982128c30d8be7041608d411582310d6a029407a92bd140e480496d92d9189e2ef450b838706fe0764990926516a60a3250bd34b0d6a116423d8a1726d641d43ac90730e263bfa50bc4590b6e266450b82e10d8a1af435d9073172a4dbc0a2918b1315285e22c8a17147b28ec6598a0c942f1b1480b89488ba71b144a4893f0ba6250a4ccced120e627923a6c20b046a08ac118816b0d4e06948cf846f01f2139c25d874d1332285a510c2db154127ae2db937313d628245118a1b262e288250acacf15b636dc50a8ad4942f26bc4d189a7135226ac2d38a1587ee3d6a4f8d2e503b9266635e86bb021a101a172c6c505ca293c4f88a4b142a131433690dd0c52465a3a6ca070946029496c86af0d4e16dc3488be70c362ef451e828d047626645589075142e1d343ac90c716423fd455b49998d8a46c491e8b95029605244cc523d8d8a0b9449c8941128e24fc97e8944a3630b8416989389da30b841698a14947b4af405292db0b6e1ad496f905525ca05140ee85591da22ac48d889e90d924d8c5ca85a7147946c6170894c9da31b147688b95265d3b46170932e940f006401380be8417281c7788a6104152bd676889b08417281c7788235046205ac35786a704162bd48c1c4a30d292bd64d090a514622bd45729169815e169c6b650a5a0e60b8449e50178b4e42aa659c2d320e5082e5038ef1046a05ac35786a704161a3c311861b260e120419081dd197e06cc5de8f508417281c77882350456082c97a92f309020c849854ac183c22dea105c4a3140e3bc411a822b046205ac65993290b8a2f9c9b092d50b6e26c407c820b032a1b0c56084d90ab62d42659c2352652))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec6454a158a6e4ae24f1c5291cad275607f8bfa8ee70a541b3828e8edf1a4490086948edb149428f8e5487ff1484293852d1e490cc672083af1c6d0ca61948c7b190210746444329865210d420f8ce4865333142108cbc857b107c72541ff88ae11ea0b6ce251b1a1084717416b83362d52060c2e10dd502b63638b7280ff4a5c650403399623b741b18ec0800708ac11a80c1258603dc078808702d602b4001876f21f22984041807f00664ad414683ff041602841ed8be7064d03060b586af0d4e1a5411a822b006605ac05680030d6a05b49ac8c3701820c6c18c83c303fe06cc0ec854f070a0af403792e52322034c05141ff866202b40b58003006608ac11a816d01820f0c18c8b0706a212f43b790f904c2039435a876d065215141b5931b08aa1a842e78bc9080a165c3b9820503fe3814700843b13a92616157898486534d641a88261070a153419487730f1f08143bcc1ff1c051dce68281f918da20bc0fc8d128edb0cc4056816b000600cc115823502da03041e18c37160e08c43b790f90d5e16dc35a81dd0ab215141b5931b08aa264453685cf179227842cb9363059a14ee1698996866b016435d4331815a05ac0018033045608d40b680c107860c6407283310a8a0dac98d85cf0b2e082a198d35906a209841c287790a9a1e3c194c1b5057b165c0f690810a2d03061bf80c107b505b605680030ede43e453083350a9e076405684bd046a08ac019816b00060984072816d06060f0c583877306520af498d85cf0b2e278c4f5876d040a016c6ac42bd8d6a01bc62192e508a64aac15e432983b2098435a8f811afa393c67485210d7607dc02a8ea325ca165c96f87e282db0cd40ec803302d602b400183ab01ca14ec0b68cbf06520cc2505c1f91a4d0ca60ec8329046a08ac1d5826101ca1ad496183db0b2a45849bc89e325ca01543b692351c4d05b60b68f50866b02b4001876f21f2298411a822b006605ac05680030ede098407292c3066a4c143b987790f1e4ba400a8be71f491e3e4f1878f13d734240ff8e068f1f20bc3c749e398e607fc651482f80b21db23c7ce5b03ee346a3bccf811cf2393c67480590a421aea3b9d3131ace15347b181ff0ee606d42cb882f0b9d1dce1028e06866b0f6c8b0820a8653149c28d8e4c818315340b680c0806702b405a80b302d6000c87c83ab01ca1ad4115823501e603bc95e92c30ede0cd40d981d924a24b94037838525523c04019935706520cc23b7c6a70d6a408a19ac0e502d602b487c8003016602d4118822b046a03cc07780f525861abc35383350d291db629386bb806e3f940dd433f87ce030219ac1dd0ab24af405283ab0d5e1ad425184bd07a20f2c19a86a1264e4bd415e925106a20dfc95a828d16a60ffc166833f028a1aec1948bc914da1d345d889d88d770d443b686bb1c5a3a3c0fa8ec68d7716dc35d8b1b132229b49b182e112851db67278f1b19d2298c73c433587da4ca419d83ff06690ca619485270a4a389a194c3290dce389c0fc8e8c8dcf1f3c01c92468d7710447248ea103ea3b8a24bc1f51dd50ffe0db933e866b4ad414643319e363cf47c08abd19d10ca665181f919290bfe02d80591a2d0af6836933d0519000e0b586af0d4e1e3c00141af8c064cf20b6c3e707b5000e05690f90006021c24040d5808231ea045c527037500ce1e38fa507da4bca001c235045605ac05690f90756098407286b5090211ec1a884392586000c583803303b215142bc836f06ea115c1ef83db097a165406092ad07c24d8496a828d165246e4018808b035e278c06a81ff040a37fa06acd2103f2340a045c08b1932329c0fb8c768117022c06a805b187a0cc206ace9503ee38d2045cd5d1a1e36246a8805b0a5648d2019c0ad02d643e42408003160e08ac11a92c308f610e41a880e50d6a05b418d831906d2115c04580d301aa03649749327234603ec1ff81091f62494497280330669022e61b822b046a4b0c0b580ad01ca1ad459482bd07da0f7424b86a1097a4cf4205936920ba03ec00f92d525ca00ce019808b035f31c40ff8ca08117022c7d79292811735540ff8e90806700cc66a8ca7190e31dc64d8ccf05fe02340d7803b00ba1db47f3403381164a4c019803519f1022e74a8dcf1e56357473581af011600d417f80590dc62cba15ec6af0d4e1654194868f0c3607740d982bc892f08d411580e50d6a0fb41ee86a1097a102c99e8025003e4da497492e5066b3db419a8ca503fe31d219ac33500b635ac01980770de21b847f38e70866b3a4c0ff8d5a82db4d9c2ca83da800708ac11a80ad02d643e424092c308f6039405980ef01ea02d44f593271f2a000c0ec836f2325000e35e86bb08f64c9c7ca81930d424ad495e843909020d441d582610d5e1ad4505919308ae0e042a7816d07fe125c1e892510b9e120c870825f005e161402a8a150dce146c001876f0a7e0cd43b9872319261f0c63f476f993e07e46484003947a4a4c8ee8003006e00d43b78d910ef20e4251eca3d006e00d46c74a3d80ee1bcc38e87ab1c611b9e51e8ccd194a32a46428cd3192e0bf43734a3d947a290401b80351b35290603b86f10de61b8438e833509d606ec71f4a3d9c664c546e64a15942a28f466a8c99194e32ac64382ff0dcf023c1c881ab01fa01043734a3d947a4a4c01b80351b39) (ReplayFast.packedGroup 6 0x23d44a180a70452257482289d9177243f425184a9096a265c4eb9113138904de3618136a52719d482052858b421a422eac5d521454a0611989daa4fb07ac04c92e6a4e7187c332526d8c6a199a935c5bb0d8e2d446ac52658d8e448c6ac50fd832e43f2906d20d1add491e0d78be2a47b0ddc8ae482b905620a4017523583ae2fea917c9cf056225ba734c1011cd141de83b8e36a41b3c341de8f70a40f16441d351fd8ada15dc28b51dda4e6064a693c3d91a4e0f7a8d9c50b0a06160a8d8c1af23720a3a4f1c51f13c5466620884291aed465e7b18f45076e359a8c9c9c5139e117c4e3518b8a0a13f42c14d13836a344a8c4c57d188145f631a82a4848f091c150517981e64cd26d0c19d11f10f962de83e48483150414c85610f6a3e6c39c81c5001a09022c4c41d231236842c44b698a562da42c4516f8d1a34f21fec5ed07f9121e2568486a2d30bcc2e586bea17b066c85e51618b9608e28adc5b10bd1454e2a48346a26f1b4425d84e0a25712ec0995093897a0e6a0aac15521253a560238e94a1d3196c24050e780a204aa870c6cf0bd1437e33d8f41093d4086240847b066e40841f850d782ae3f9420490d6a1bb055c86bc67f059542ae3ad82f69ea30df47a8838499df14e467750a785f208e2852c5390641426e2e4834107e13d0618385351e81424e0a8802e87330e6425e85ad07ad420619c85c907e141f60548b94a0a3021c583504787d60fb435a90218316115a80bc67309413f960ab90e699171b4425d9333191519ee33b867b0a2d3f6636792c89f6303641f84faf80a23e927c7d2bb0b063e2e2a483f09f0b1ad41f384569f030064015812a9efb151c31b85169ea7110424591050a1a10127a8c04b0ed512662c7859109313d062c885169e7b178435f478b8f161f6a799c371240d3cbe368919e8b170a042c54f2b8da21382792c26102593c7e319865e9e3703cc99a8f13803e04aa77fc36d06453b8e1b8916c9d8f0f3475ec09701753a860798b789d2b025c0174e93803e4162748c091012e3eda747c3d301793a36084802e9cf30c0c18c934e9ce31b6c2704e6b8db640aa734c5f10481399e2c383908e33016438c4e5b9f3645ba5bac5b909662dd272ac5c320a21caa10ac0d10429392625d87de9c6b185c30e8bbc9c670bc431a86be863f028418f4e0180de380270fc6330cc1383600c8027017538167c281d49c0315541a54dff8c7611526fbd12704b137c61e791fc8bf717fc2fd86be9bdf18dc35f85ff08ad37860cb88f08be717d42f986be9b9f065c8234db7833a367616982f69b37034483e4d918a5e160a6c7c6310c5e145a6c4c6cd1aeb0fec3304d638b262e626aec6d5212a18bc30b86609a0f08e407185cd1a0d15d62b585749ab719cc33786ad08e62d9430e928d067a404a6acc6c7233115d62ba90129a7f1b3434747a5866e45fa201c6c123321e943d387e10f66193c34f85da80fb185c5b2407b88061282000c07d000201ea697c04f1a5b14cc7d24d278b220ea2692c347260634862a886be9a37420c2c14a678b7216ec5334d1787ba0f64232c5371f4905de23281769a2706cc1134d079f7a33e6829822699470674553406980d20d225e3c19d05ed1f460ce86c9178e0bda3e5c6c11e5d08562de912b194608520bbc5b90d82156c2ed87cb0fa21e4c0bb4707808206ec383811c99db3c7c20d8f1299d306cc285850322f905de3c2817699cb1d241f54cd58bee101253dccd305ba0b4c53d4cd39f1629fa56dcadb1e4d333e28592ce999316e45534cc5a1ae03b2659c0cb2369325e64b85da995707f470f4ca9868e1d261a680691f6d1cce02883228ae316641d045678ae2159c809416f85a6078436485bb02de084c0b9817522f105be399901d0e921d44160816f218d32965bd912b19471e1439b4c9f8ad215cc8094383870631425a7c6d71f81049e296841f169d0486093800502412dd63638b749937151459c4bc9860a2f22511c4b3094a288a64bd22f0c9d325601a915a9923042c89b4171894a05c23b6c52d0ed9322e339927c9913177c97b4c878c724aaa63bc639256131d62de90e898e7165c8a94c6d8072399a61ec0370f5530be36b92c097f718fc9324be7827646ca5eac68d05292f262a68516862316a47ec8310960730bc5814b8397924b8c4ee44378ef210da5b9c8d511b20fdc4684b558b2a0e825a9cb531dea0d647844b5386be0d4c7994b2f9e0a0eec6b34b2b80ca384a58dc5450b9d2c4e7d48da5085610446f24b0b9c3e34fc0fb8e84959b2b3450f84a915952c1682983d895fb012c3db4af5875a357a531c4af096a2c4a527ca6315ea293c0fd8d07083a344257ac20103ea349420e8d2e95db07dc73f4adf8a5a01145c14ad588423522531cad514c52b6e7be841f1be12b560fa82011a410af656a82bd1b3d2b5620e84351b292b3e02180451b252a762948043086a426c30a49eb93d62a72560cf591e5a0d7466b4abd8d8e48349404ab78d8e429c2ec4ab3848a391a558c46921191de63bc81f921bd1de63bc8d04941714841ae805b0d7527ae50589ea953b3a8c6be81f71c9d27c654e89f0954f2a9c8634aad8c3e1202553d0ad26b52a8620a84271ef52a7e216842508263782531cdff03f6340a52bc1f518d9293e7068dff083a3812525d093180529060d1905a947b)) (q (ReplayFast.packedGroup 6 0x1e8c38783db014a42ca09ac813255e04d46e08c6a826b4abc420817126fe16c415c80290a1e07cc9ac888d026a08dc3f941359032210436182e7255e0c1418480c90e2e04d432288890b7a130c31381fe8c8b4abc36182e70c56130c2de882c89ab210418283070612237c26a88d111ba23640b888d517c6223c32282af18d622042de904711911916182830902e223545f1888f0c560b9c95784c310c5135646f92af09aa233446b864511820fcc9c3887b24ca202a322c645203a16e43d792af26821eb43ad81a11b391ebe635887b01a24312322d2af0f4241ec42d44d589aa20ea21ec3f70879135646f88410c8a1fcc9c384d50b7216ec45d887302e231ac314c2af1111135646f8841060a0c2426a87af0c5218ac9af47af85ce4abc261885889ab237c32287f30cda13141738841255e0c141848171094a13543d087af0c5621a42ac855b10f222145f188aa90f30c0c182937c90d34abc4704645829a19b426282e710824abc0cf8d590f4219143148b5710d119169578d590f4213144208305061219144658be3111618ac434c7af0b7216ec9d588ba8c8b4abc6ac87a1098a129443486450c561ebc2dc85bb117a0fcc43c4645a55e35643d093670f5e19145b54869a55e35643d687a1033e0c14184934926ce1ebc3138457026a05e406480cb10d14d9e2dc85bb10d322241f98868a6934abc6ac87a10c561ebc2dc85bb26ce0c141838309208e21ca446cdc1104505ce44684a702e522361738841111a4d244675367855e31aa8d7c4bf235e4d9a9cfc0a91a8d4dae20e8d6e9e9f0f64014801b21f202da675c0a91ad1332e18383091e9d33066608ccb06aa33aa5e8c6c317a149960cf9264910b22142ad888e911b0c1418486290c562232469c3070612234a444c305061222245f188bc90d30c14184886917c621e29acd2af26b200a49cf52af88b24abc9d293aca55f0c14184845102fa4abc35283031f824dac1be81db06fd226e44d885ea6d74dac41353b18d92176a9ccc0cb01924e629d2d3a5104e117441853a5a762210422c93a4a763117c41853af845e203a9b5c45926d620ec2368840a75b144c280850f0a1220ca76ac3b11da94eae1f98876a753030c1f653a781522ee29d2c303060a16041be53a38c6a198a9d0c0a717294e7e90789ea9cd3081470d4d4b9ae2352a39dc63505451c9e14c8e690e761c9c9a84ecd9d9a0d54774539d85f22b429acc303060a4c349ac4bd795be38ea38cc71917ad462631a9188a6b34d64413539b8b7616e49ccc87107e622ba919d23300f14e5e35686a30cc5408e3669022a6a3150c9a853959bd2107c7bb53938cc24e463568690a71f02dc1ed538d8a2614042878509060a0c2409a845710654e2e1198822a71312f49b85387860a0c1c98d5385860e0c2480b4b1388b22c4a9c1c19f01d145ce0cf917309b52ade2dd8ab6a7034adc802537f860a0c1c9b0537d810e0e029bcc4bb26e141261719048a6ef067c55b4b518b6a4012469c8371fca207a446c88d17c6234a470cb5109a9237e9bb88df0d8e23829bbc6c10d8623729b9cf691e0e31be1d78f4698d708a44114a5798de295c6355371860e0c24610536f8b724dea9b5c633255d4da63d386ff23354d9e014830300360c1c05b83d8a6cb11d49724f798c6611c495743f38b9a0c1418380e307e53c5e0bf82269ddf3de420f8dea9d4b3dcc78b841d1efd1a6634c8eef1d0607e470e46999d4a1a647294ea583ea080c7524ef986ba3be23f4c5010a1e0c0c18387e911614d862e183ea9f77038c7dd45898a5216229afc88b17c6232a9aec22d03dd4d5e2ff8404a6a7390c13b8ee0a69f14d42da44958d7e1254958534b8d161a1435f533f92da11b44bc533d8c421992999c2a70aa218fc90247e98b6a1fa2997c149096a0b6c05790bca65b3c147b284351ba94cae6ee841f1eb94ca625384b50962290a993c6cd08f2199a990c5510c6648121c7c3e1071d4c5e0d28b4ea60f16342c786bea4e309fc13b8eec85370a6c93853059296046c4bd52fd8d9a199a979c1131f912636979898c9c4f389c722841f1b2d4be613e842b16b938b62fb840a8edb1ad43538666873f03741cf43ff87fe1db4716851b1c554bde30b861d0a2d393672686491ca14bd636c926ca5e725ec15589ae97f31b4c5fc4d71a33235c420e8d7ea5e307bc0f5859b05954bb62a88633069d368e2158da288030c1419e813b08a6100428b52e78a3e150461f52e58da212fc27052e38bee3d024d3c943134d0e7e1cf8fb696bb14b45ae52dfa01a3f52008c32300220c8296ac19b0952136a967caed1c314b262d384b5156d4b1636b8471233d4a6e0cf929a848317bc1348240a5870cdc7d84b478a822d1a960c5551faa0752248c59909220e9a95ac0a10b3a07ba958c5fb08154aae28384ff0b0515c62488570a52f122c2054cc5833a0b840538cc4a503065c0549114a2874d4c7ea512f816e10da87fc7590f0a16e406590ff01961d643ab87010f6603a48c780a50b420f723ccc4cf225d1e0e893825e891302bc5ca4173871619b40a690ed09121e640b9878307c5444e0a0863f038e0aa284bc5ed01fe425a1f7c1a5012e0fbc35386bd0b9249a48cf4e8d80923a32076c36d23b5039e073817301d9122626d91430911250e4a1928093af11d481b49438462) (q (ReplayFast.packedGroup 6 0x8fe0e284f1047d143e2208c428a130b2c16385018b364882277c6530cb21afa244c4ef0ec510f6318855687e736947d48b1327290c1e98683f3060e0d4c66343f399760c1e1ad83611de90c1621484131e210c0e2128423081e3c52160cd371db605746d9422f836e06d433f82ce82d3120486940eb81d632b41ae8ec481d70d5c1aa8cb4805b14a418a4029833e4452011c62d0879006e00d87f3005208d441e401b81ca00a40758351005a008c181801b060a20f404485bc80530b040149379060e1d64389822f033a20dc418881305c2029c0a584ad02d10c1e11786c9178e0b844094029845e067436492af107646747fc87a70f5a1ecc3ad8489005216848db918f0a260fcc170885680530394014830300360c1c9c74489a55e08bc8ce87a70dfe06747fc80e50ba21404014850f0606006c18380bb0b6a40149cd939926f6081c07442c185821fcc9bc802d1ef203ac1a88305060e43e49c38834858320ec11792af03423fe428482dd05c21fcc11592af045e1b249a087ad0eb6068401686cd103e19d428988490b76187c942937a845f4e2c41e882304621fcc6358819045e207c87e881281d703ac41382c1005903ae413802d0b020c0c18283810c5220ec03987f301d620f40cf92af26fe20b424486cb271503ae0cf92af060a0c1c3638d590f4e122437f882d275203aa314c02d0b020c0c182847506f916f62be8c5a8a27482c422450985a63fe226ac5b5086d132670f84c588f21992261c17d05f1018e36680628913032c60844878e7e1c72184c6af0d250b9e7cb875c8583160443c42378c6a0a9a117c8230da631ac33a80290a1e0be40bd81ef059904d60d182f8805b20c41178135005a0fdc469422f846e210428985010052143c2848305061208ba11bc02d103d04d6016881f1082144c28080290a1e14241828309026a08be4198be3103a0abc5688c6b0da64e740bd81ef20a904d621c813508f64abc1848f5483ff00e49194179838e2d6a09ac4d502f204d4181830706123bf47a181ff082e3d347a3868d1c6e3b4c1018f4a83ff0c0c18383091dfa10747a1417982f200b49bf882d0716234a0bcc179075614042878303060e2d420bcc3ab256d05ce3568692826b04d41848307005a225c7f283ab02e6130495b87e882e71b4409a802d112e19d41d585010a1e05cc2da869482e71b4409a802d112e19d41d585010a1e05cc2da869082e70eac18183070d1a4e0209ac841026a1b141848307005a225c7f288cd10b205160a584af05c2122209ac02d112e0c241838fe5119a0eac4118237101204d442c80a926fe4d5445d41358052006c05d402d82e600b409a937109464e140a2938926f24abc11a823111be208c16a8b9520e602bc45b4173805a04d49b884a327124de411a885310be218c9c388570b724abc2d38abc805b00b4409414d8dc601e2016c029026a4e2400d802d004620ac09a937910820534361883a829b04d49c2817b029a416c411414d85aa04d49b884a3270a05149bc92af27424cbc407413582e604d4368802900360c1418381ff029a139c867817f01720fb4261817910b2215c25591a082f31f7c257817919d620220bcc5130a02143c28487af1066332c416414d826a07fc0b9814d0cda2104251862902f222e4429937f115e08bc43882db03c21cd4160422f83fe214c635822f0d8a0b549d0880682f318a40b98307061205e41f98c6b05ea0b9c46487af07162dcc7a142e7908205e463586c507e61914251813503fe05cc014830300360c1c11780b9200a1a3417388570fee032c88442e7908231ac362819905aa121c3ac82f682f318a4251813502e605e4440884526fe21cc876879d0e2a4114952882282f318a4251817302f2218c9bf877f10ad05e63228629094604d40b9814d098a0b9c420904510461b140cc82d50e2e4dfc3d7880b117a43b42de80d10f3a13240bc86272719202e36287eb21561e723d7c30506122f8c568471790460b54362814d060a0c1c38b931b0efe232238bc82320fa2042322c629094604d40ff817311a222c442c937f117643b43ce87150c8a1dfc43b4645a54a31aa314c5d1026a07fc280850f06060c1c95b8b5109a913766a3936b1ac913560ff84c2890f0b5433683030612121a261c02d004600a400d882a890f1c4c3ba9089090e045c2108db882e704d4014830300360c1c0ff88b502e602fc802417382e604d40ff85010a1e16d20ffc303060e12fc7a74173919a04d4181830710b60b6c8d788b5256e12dc057900522de35bc18183091a6a107469c41359082135409a88cd11ae1b0c9578303060e05cc45a85b107b60f5c052885b0946052416d90bc82e71b0c95784b102e6202c0cf84c309ba21ec3d68c6b0eb636da0b9c23710460b4c881413582e6135409a81ff2715130e0cf929b015645120ffc4c3255e39943d087950c5243b49bf81fe8c5321041828309116205c44598be3055e221a261c4a5094e22c20ffc841117605c43144173826a135445b81ff10821b1446784ab26fe231487681730f3a16f43ad887f1b6e4eba0ffc8b7119e12ac635887f26fe1dfc462413589aa210409a85b1029a0ae4181830707ae0f6c251885f014a07fc362889b172907fe18383030b620f6c014801b104608dc05b41358b6221049578303060e04d442c8bd10952) (ReplayFast.packedGroup 6 0x22a447c34d18b52236319866290f3032443c488b896a4e9a444c57f03b9221e0368c68910b055c33f91a708120b2a441c0a7218522060ab910e90ff0384017487d85c2440a43dc5f724ce417243cc19f20d121de22790d30c6e096a05dc097009e0f1c05d85370b221d8a43ac6730d2121ce04980be90e3469c9188fe490df450c7008bfa8ef7066c9644565816603e21e0c5a707821dec2ec456380a2471a275c56509d6158a436c03500f121ae2a68d2090d30764113401b80364bda433c01b1d19219600d91fc90c7006c86f486180363a5233dc01b0cf5217e00d8f7c82ab006c0aa485d8036327a2bac01b0ae9216e00d8d5a8acf006c2b348598036357242bc01b1b1d215600d90ea90a7006c71a485180364db2427c01b1d59213600d8c5e9097006c92c484980364c02423c01b24a1211600d8bbc9087006c60348418036468a41ec01b232120ee00d8ff6906f006c78c483580364252419c01b20fd20c600d9006905b006c81d482b80363fca413c01b1fd5208e00d9012903f006c7c9481d80363e52017c01b005d145e00d85169037486c4be481989522ec2409c49d1a4d15ee2bd863308e63102408c47b07090c162128304901f16ec9d8480d80de4b02405c5210f8920262988c9a8ea714543a947358a2a1cd2403c6cb2681201633992a2900714b44f148018a421f0a3ffc6d905f11fee0d08da0848f04e4123407b82a201ea3fbc5371be101f6317807c873f17141cf40df8036083c11780de8ea718e497f47358c723ff238bc4b714c518b62168aa08a2706648ba42d581b23eda014c6c7005108f640d87f7112100ae31681b7036a391c11e884b045e0784015423d8e6a06dc0da8e47045e083c0138019047a144c16a87ff016e1d4c0f082391a3e16c440145138e2e43e4503823d036e06d472385030a221fec44985130ec61d4a3fdc1b50ef208bc281851103c20b6c3b18e86847b0bd41188735036e06d4723822f004e006411e87fe8e6b1fec0728027003202dc39a47fd8da2445a11ec0b703c208f23fdc2db036e06d472387fb0a26224a3fdd0450e2d1fd60cd903c8e2f1c5c11780270032078431687fb03ee07e43fa80b71a6d1fd611a81b7036a391c425822f036e06d4723889d0b761fd23fdc62d1c311fd611890e3112518b60db81b51c8e18b2398c67320811c5e0db81b51c8e1cc444c8717100a224a38bc1b7036a391c1178027003208c405b87ff0ef21c5c119889c8e631cc40da927e8e631cc401582d314822132015c1b51bfa06dc73d802b003209949a188468e6306dc0da8e47045e009c00c80b70ef2201411e885d0fea1c5c43087310c5b4dd43164731836a1d4c68f85b10156214238bc5bb0d8e1cc481f423d836e06d416d8e7b1a3e029c40087170ffa08f49ba87fa900b06dc0da8e470a2639fa401c0af10091fde157883e8fe31b5c27347ad836e06cc39d462d8c5a0b5c171884a8c5b220c16d884689ab1b1c2dc9079233508be316822f04561fc2167c6af0d2908be11782cf0c5a1eb41168229114a1354450478f9cfe07e470c44d581ca009c0da801909aa168489744d5819616e43638dcf109908be167862d045e13543c7819f0f5a440c25187f70186344c2db86a70d5e2a9c2d086948fef067c365910321823fe422c8803236a029c42a478f85a608ba26ac2b905ea1e3c11684d501961b2c0da92cf218508be167862d045e1fdc116889c8f1f1eb411688c6845f1b2c0cf87ad0f1e440c8608ff908b2200c44a822f117e12a442a48038eae1ecc3ac87850e02128c2dc8cb30fa2332487f9019173a176c1df8073065615641c288a68f1f1eb43fb8895036a1e3c89d81fd0406380a3c7c1b503f6080470142cf859e18b43d688c3045a236c114822b114620343c782d30fee22623c7c19d0b7206d4659878f154d1fe6367915a8dd738441338d9285ab20043ff82d50fe90b3e316822b059d144e16982e11095135645282d311390b3e368862d09aa0b3c28986ea8fef06dc0da82c7059206143578d128dd7006401380b70f5a145401581b3097e4524972817b08de41648958d270c8b0ddc0ee451389aa18b4167851306ea4b92289c2cf0f5a14540158027003202dc25f8d2709ce13840bd846f20b244aa167c22d0a06142c00c85130ab2160c0ed82291f4a452400c8027016e1eb466781b7036a05ec0bf8d130b6e1abc16786eb05ca1912375c17b0a2a00ac013830709be11c49228d268c8b213c45686eb113d144e3d68ccf045a06dc0da914902f605fc0d38d130a261abc16787f318b622a4401884f115a227c17286448fe700642818fa48fd3062c11347af833a332226ac62d045618b4706822d0a0614440da84d48f5b038c2e68d128dc716842eb4645814e32ca316c0270032210c32280b7140e1b8c3164735814e34da316c1b70a224b2c39a862d10d91d8e11a85b48c8b19140da92cf0ec51e762dc81a1154d1d8e3228d368ebb2bb469b473f8ce61a4a39ac71710ce19140db80270366006411887f9108602dc0538d15053234c238bc1b703660a8c15087158d4a130a322c1b70c8a21947c0828c8c8b191443582d9108508be0ab822e8dc721d425b84b310de43e443e4645836e06d4723462d90d6210c16a90f9220621f2314c5c7044d16f635686a5228e0b2a289c01900420222173c2e72339)))) (q (q (ReplayFast.packedGroup 6 0x33d620f84351aed0436086905899e333c467d841d19e93216435834a98fb31f46e28c8506ae373263ecdb906c60d5463e4db998f60d746dd4db78c7a18e428b449f82aa127a6d6c447211d16662cc84cc9b4b1d143324da19aaa351c1aa8d6a9b3b19042664d8f8b26145a6c2c27f166935f601281429abb2fec23f4aa9944e0b6c5544d5b9ab63bcc3258ee89ab719243268eec9a7334e476283591d7d34e61a9835f1d9d34c67608edd06aa3b2a60ecc1d024934969458e989a4319bc28b4c5590ae1982481c0af0156240a075c0eb18aa3afa68fcfb71c02316a120c6490a3a090268dc6930d5a155c4114d13870211241c34d0f9f724012675ccad0d5a018a667c09f180502de04980b6999706f4004883b053a236c28b4cb5888a32d2664c441196b405c2604c4b98963b02657c1bd0012064c40f88be995b187c64fc6cd0d21326e35686a30cc1157e278855e98d72f146c94871812a16748298871075131a635788090d25317e0a1819298ab3b3c1b18cae98a3202c88f84ea989b14fc6144c4b9db60eb47694c479d9632c41ab8ec0987f215c3544c3b8d0e17ca614c51f187d30963508842983f20ec28b4c1596b60b92608c6b103a9303662086650a6a215a603c107005d300607a80ef03252fc647a88e70236238a5f0cbe11a1e146c6864be18a42149c6c24bd9a27a096409c8bb0849f19ec5d041e9849e07a40174bd1a67e25f25e3c155093908f611e8820978b09f41408e42977b03fc71c4bb5a63227a25d8c237054e151c2c1411f8a56047a1fcc43b090a1ddc3c48e67001e0fe240ec81d08a12ea635c86ab0cc52e9641d825a974316641d44b938bda0cba5c5d00d21963eca5c2c203170308046be4b7f84fa09946d64b7784e23aca0a9c153029f053c0174b73813e0e9a5a9cb5325392dc695a8c4e96df210407c40d181a240525b3cc4f035d2d8e2108ce0898709142614b61a0e2164c1ed4b5786d2143a5a8c6d1097e139206fc0df044d2d0e10b92b4966301ac033819296270d8c5ae4aed80b60d744364ad1807605747e54ac581ee064a553c2c303252a865fd840894c714a484e4129809204a251cca3914c637942178dbe94c7105c20c8dc694732b146f649e38cea1a4a470c09d0325237e31a86608447088c98748878c6611cc333405780ae221a435c05710d5226602b889889df015c27748dd80ae37da46dc057260d125602b849491b3015c95848d780ae4d2a14dc0570535235602b91dc91a7015c7df48d180ae49f23c1c0570f05233e02b9168919b015c6f748cb80ae2f62464c0571a35231e02b92ea8bf7015c2fd45f380ae17ca460c0571a4922fe02b8e049153015c719412980ae04a243bc057210519a602b86689077015c893482d80ae20ea086c05702191f9602b91288d7f015c82646b780ae1f92358c05720c51aa602b882c8be3015c7e344cf80ae3e8a266c0570d7d064e02b8192894b215c331418f80ae06cc34086870b5a418c28b40cf8dae11c478f4057917e312c8358643094a015c1bd8c5116ee30a4067818f166a2ed2252c8bf184a312a067c057019e313460a804b0f6e129435844cb8a8613e2252cc15019e31349008b3080af2d0c25280570d521adc460906a894b1adc35480570cc6132c26784a4831317b443b4057917e312c26683ab176a22fc46380571152062460a4057806e063c02885391f4a0d446258ba718a2015c2f848c7917e231c6258bb5031e22a48358c511726190c02b88aa918f132c267835108f2312a45fc4590996133c35b8b83204622fa2f8cb67224113360678c4d0996133426042438be2090a462c3d120c9162e2f78299242a3eb42c548c38ade145a460c6610cc6132c267858108f122fe0c784cb099e25cc45ec97908b625d2358c6b10d521a4245dc5070c4922e62c08b82916f00dc8ca902f006e1f9a459c02503e10e0e47482ab11d9063e0c788b9117a063e35b818f11660a9c45d81d9070522ce45b88b2917722cc35b818f037a0a9c45b88bb117b09fc13b8c0c917722dc45ccbc504f62e9245bcf8717e22e841318ba4916b00dc5b448b3916609f413b8b8a91672e1413c8ba4916315241a748af8a5a09f445742738a5609cc5b848af96c249d2456c51f00860c5a38ccbbf0a5a43d493a40cf819e2e02252cb831895033e25186b10d52033c34a418998a21c641c140cf894a435462380cf0b5a1ac40c4841b082e22b40128b93020e0b2c0f888af18022ea40fa8be0915f0f4c59848ad883622b48738b92915b105c60a48ab80824482454c65b20d5229e0ec82a6914b196c23d48a3a45e268a450d02d138d129625186b10d521a4a067c0cf099a22841fac4a509660fd2252ca39094a28da268c50d09fe16d2067c0cf18760eb460a84d1019e30ec1da91ff16dd033e70a80ce89a3033c62a83b31875033e26684d1203e033c4518c1f077e2d8a451c3b907762dfa450c4cb099a22845228a3b09562932450c4cb099a47dc38b8afe913f11a483d489d85de132c368867510d516f625d90ce898716f496e82a50d46130a44dc467139522662f38f3c8c4316b42d988568c33188430c8516912f257423489648517041c145812e912b0a0484b48778a5a011420e8fe08fb314a421783b90dd21f6209dc87702761142449c1570cfe313c16592b511233fb47f2408b8e36) (ReplayFast.packedGroup 6 0xeee78a83bb1e9144ee209842d1b29216e31980030d9a216c26647178e2e2912897ce3f1ad608147b65129935226c422f89a69f9710b47ae4e459c8a365c2108e509cd3081c7344d099a123f2c10282071c31449e71b83b71c81447e71c841d1c85445e297856b187d27be2dd85b913dd443e08d893e9a93104c6a448a19142272a884c6870d02373a57ac31f1f790eee1dd8af4a20b0ce41ca8516a1ff3ef484750f7a10e139a24ec67b093939ee35a8e7aa07b491c23d410b821640f26e0ced115510ba617488229b7f1ae43558666947336fc51c84331b8143d636b926ca1db4b1c22b50eb8b2a0e82873d1050a1a4a5a72cc10f0216396412c50e38b2a0e9a631c6cd0cc10cce1998c62905720ac33247f98da61fe22ccc6a10be516562ca8598880f122c2034f499a8e0ed477e43b19e120ec47a450df98ce48142e482d480fb01f441b9018a1b700ac35450d58d6a0b5497648cd8c3a1aa22eec5dd1199425e84b92b4a18b1b3462a50c38d9a1a4a6e7c2f11b9d42f676d8d6902b6375a859d28d17050ec61d88d6a9af335e40ad8de6a157000c46b509d8d824a0259dc2c31676097a5b0c50509fa14345b05097a2fe3ee27efc61f0d2d197e35686a30cbd0cce7ef83329a9f0f6c6a783dea12b105c7bb50198d9a4062844c84507e1162e29a868711b616d20f4c1b503d1063e2d9818e85030a042c54c2584fe22d2441c2e111052256210889491370b744fa48698bbe30922b2c5cd10d1034e069856490b715d442d484d8c7e213233cc6791135421e027924ea10704e486d49e38da6278a2dec6d10b79227e361889e8cef01148ca407b8cee01ea83fc48b078613f41d3802520fb13fc205507b810a020483cc02b005d41de2d785ab1e0300ac28b46b1837a1ac2412c8251e0141ae17093a085370bc414d483da57e20f2834c3c9049e204a455c5411155343e1d58d0e9f67313c7d950659dc23b0421a8db2a0c71c647824f939f2638ea811c5f92045207e15292bf103d3c4678881b305413c567a38d6907623c1a6e0c41b1b823c5282bc60324ce403242ac2a1054e06dc6db483fa57e215241cc5fb08a5209641f883908da2092588cb11135941364d6898b92f20aac4c5498192da0aac4c050478036198a81ec10f0325226e12682c884e3226c4e2426b84d636d470d82711d552cbe5978f5e90eb21d434b4ee5813a07ca6dfcee51b7e421c51c503b99b63c1c1b18f66a06b26cc23089c6906b18cc97e47998b5e1b3c41a88230f3140be2408c489ef31b3c0de800903663de26bacd75099940b63678694a04717dc08a501990ae3a1c34084cca02b17cc8a55013848a4b2a3fcc67309990b3e36787f90b620b3a7fccff919d5401e76f8d37077a3b027feccb11db20d6c7654ff990b218c403146b180121ac2704c6a30d5e17a2552caa505b6287a24dc35d192505560aa849a993b07dc64e4d299a1607ec7044bdd840207d469446bfa3ce2f7204fc025013e1afa7fbc2db13ed283616982e114193a0e01991a903ea01fa4fac2d305c227d269ece831a7a07dc70e4c5f9afa064a21ec37108792f765d18b5f03ee2f72580c15516e5015e61b901b206a015a267c4cf02552bfe6a381f71d151afe35f8c5e94770fd45808aff095a28ea1fad32907e93fce4288b06919b23346ff85169fd718ec2ab4fa18a2e0ba631d82e89d0b41dc6824e5d8a6e47ca72cc2ef032537ee015801b0d2132ae6558ca7840632ac0fc8e848edf1b3c2f486af0edd32666538c9880eb00dc03a4df39cba37ea65bcdf303f2080c72c4ca7996e329a73fcfa103f2080c73f4b4b8d4a2d2a7f0c661238a199a0b4c16908fd32ae6558e0a9a1335b472082011dbd2e166848b851a753f2e6828fc7840634da7dfc09f02aa0ea27d6cf351e160d547b64895806a225265bc1f5196d3a8e13f8b5c88c7118c8394497892e3a8a74dce9b03ea3b7a7d0cfa11c0537d605a802e9be737cc0fe8df48623149421783109cbb39740fa8e609f533a2c71181f91e153e8e65081f919253e562cd81ec9f2748fc7114eeb8b3613325c0ceeb1702393a43ac87509812a9e1788141154e3f527c0c5470c813df67ea89669ef3073c7a14f4f83da07ac28290569e9b27044c082af13411806300828e9e8716ac2d788231b9d3cf631981429e3f44744d847c9939e1f244d14f1986ea0f62635cc6b178b2f1413f8ddc9e2336dc1524ef380a21192774c3df097245024a8c94f12a22592200d0f708022f9a767c52f0b693b1643883d69d7f24cc08d894e9d6701344394ead8d6a1a9c33148478c7e211a33ec6790cfa219274cd2f31fa93a562a48dfe9d1b1ae40c684549cf71ab473d4e8790ae197a719c6cf1c6613322a9c5530cc218d40ea4951855a254273dc59f1b6d19fe33f92489ccb05040c94e358b6616b46db4d7d803a35f202bc057069d38ce435834d0c6e20d270ac5fb20b10e5e1cb8fb69c1b16c405e4e05a60a276a6fed2df1f9137de223847a9be3029c50248df8db2237a6f7c057069937b694184049bcb14843834dcf9b6e13326e6c6cd1151371e22c930882773fb409d4dc1886228e26dfca39086a3b926ddc58f0cf2145a6bac7990c76145a5c3cd7509010ba619e855680f32e1c03c413785d2032c09b4db980361e026bbcf710c923db26a7c48b228133ee6a986491a9d)) (q (ReplayFast.packedGroup 6 0x12143d74a9987d60fb43538a989c9740a4847822692b716e42dd895a9b3f44ec72584151b3d06460c886bd1f6d418e19c85c907d53dfe19c83ea9ee73edc1f685c9069938be71784330832374a230c46112793bb64228fb685830b0401dc03b00823412160cd93007a33ca143c28705813b566c98e390842390a766ce2f1eae10846eb4e2f9bba3d7420d8f6a9bcf379c7bf84211ee538ae7af8f6508323d5269ccd391d9a3b0a51dc01724c1200e51d88031c5e1474715487f90fe0fc2764cec91d82107476b445f88be25f246acc4911a90bbe17782569d77418c71d446d939611b44e74397805e21fc1cb4b01960204ca755c6d1219d37a66de8dd906c631fa5c2c36f17092a660bf84e69123224412c4a5d9086373a143c15f02c233ca137c6810d0e2322136c26f1dda37a41368eba84df09bc14382751d5509be6d8826f1b690ba61748d748bb31b042ec491592fa29745018a99151a427448a4ec99daa3b22743c6d71d0d31e60bf8b4e962b43fc1c04b098072010c63c4717a1561a2c67a44ab8b3218921fac3f509561c5a565c44108112496220908e8f5f2c244928acb0f5e2c52945d30b25160d7c1b28cbaa5173c241b08cdc88c3252423089449ef73dec266487f81ba21fa8dfd1bf09d94a1603383f0a4ff067c9b7526787e2037490343098d4e0c22806d1bf04e53ece7d9900ca3eb1a9c2ab41738d4a05ca525ca4b1af545461a08feaa12b33d4229407b80f6095a76aced51a813dee35885ce9e4f151c46b4f239e123d6420e8f6e88bf117c4ba4f1d9ebe3d942178f049d4b208c3494a47948e287c48287af147d313e4fe8a8b095e2a425cfc67326ad28ee401852b0a423c9a174c6af05d10c162fd905e86070c141818a3b085e2e7a51dc303212a3c7238bc3f50e2e28ea526c6a522a10b1e62781af058d0c1675283051e4610447bd42c785920b1c2ff9266895728ec25584b71499454635686b51ae93c3e78781ae9e930f641f38d269e1f313c8064e598152039a01fc03f1a0933d635686b50d7235d25b9c59116e533c672c825a973f10647874b6796ce47d256dc42f1c852b567a48e43050e364a459c26304ee2e7a3c8d151004519ee56d87911bc610746e242c58b360b144598782894319ec2504a2199e233d456a8d5294374a446a38d6f153a33ca506ca0d1442286a53ac97d14fe0abc53a527d90461a4293ac30d273d49c602d931491c30264470526d98262b7c5d94da983f236a291cc01724713bde6d98e191d82049c76b490392063bda931c63324c52256324851d1129469e4ee89a7056225ca6f7c0171c2905661a681591bdd3eee22391a082b300740ac43838706239a127c24f03b90b3e25f82ce849f1794127488999c2107466b424f8afa093a20fcf5b083e376a2b4cd65083e33ca235c46b139d093e1278569045a3eec8d34569846622242bf824f24da228c3e489b317f611f45fd85690ae615fc36d85e31f820c1c0be817f22a6321c7db9071a0e210da936c24f07b608b47dd525987b63eee95a8436849f08d405e88891f7615a42b986db005612fc1eb8097049e1a52928c9dd134e0abc4c34fbb8ae615fc05286db1f7629c42e1802b097e0f5c270839508fa21746ba449588861252927c9cf12b2268c49f86c50192220a4c0c981134117062e08668911322240ee45c1805616fc2e08db8a4930ce41a084789ff300ac7fc4fa3a56a0f6264ccfa31931038609f80e0875f3b0476983af1dbd22262be88888c0318040c3434393424bec4e040e181c20d0a775d1e91dd62e624c4c0a70e9922260ee8989111217942408e4f9ec6393c71d5233a63e300a8c4cc3b0d0221ac83b4c2992f226b415889e689130c4c2448c28a28f065c47c49a9833e066c471498988b208cc919924914c2199462091890c6626a430f8988935326844c5c9ad08c226a24c4c9811316451c23082ab1311492622c9233070d49164e18c7512b148fe4e289cb08d2273a919c57d0afe298241cce950a2e217c41c52318ed6005c46c522f8bf610120c3c28f030e0a5290dc06f107d4856009834c8e931d248a951fd87ee3b5a8fbc4c11c2a405a1dfcf631ace0efc7af4a3792fa11a44bc47e5a0e21f948294487856e121c0dd4921924202bc0558904924328dc0538920a04f380481351dd87aa02f28e3c2e11ab532e61b28cb89f77170c11a8e911ffd079e0f3822699f317347dd80e319f146de43b8516a36b36dc153502797f60d1c8138551054d46be60d92b9044d393e1018ed89c0f17348d744979c0e125c10181f91d01381e7038e4ea35f038c1134ba1812e2e828d3c5e520091c56227871508a1468e82d817b20a94686266886b0c813c4e0098f12a33b36dc151519b8b2e166c2f85195954247d230ad2b3187204140818c011ffd183e0288d2c80a70c6c05a805289db1854276860ea32311a44d3518f8a6a13443125175812a45be10d92e89c0f381c0fe8e1aa2d3211416a515b8c6631028a3c46112e9035e06b92a0a28b043c1664e51a4e2386c13d8e50a287068c3ff4eb19c76359c1008ed8859721141f5414f85920b2c0f1814e86ab35ac1aa8d548e4b1c945e14e699d623abc1aa8eb6970b45fc6934b81970239a45c24ee99dd20f6a815ce39083e364a7a4c28526890af62f4902b25dd05b615e816c9e2b148417dc54105f5) (q (ReplayFast.packedGroup 6 0xfa23c1d05d17350616320818916920a5414781070f062d2414a823905e618540c4869b0c822d241ec859104720a54147802b0ee630e404283870a5e15bc0ec8c1106124ab41268b9b1a0e089c0c29068982314bc4614b498d3619040c492e507562d2494e812d18d52d2678e8e511d751e0e2d685b30f052a3e865867307362e6a3d7ce8903ee3882395c87f253919060c483d50d3600ac320903704521ebc14a828f0b5a16cc36984bd20b630e40d7817d0e56425453acb830415286e326864b1b0e080472b487f98d63e7470747af8c8208a434d9037025a31ac94e8a1a8c8319043d780850ee51ebe34d8189079e1904147823905e60f5401583870a5e15bc2d6868b0a2e20ec10d82208c83062425f818907aa0f3c1a887af03b604b463586408f5f08e41798189079e1a6c01583870a5e15bc3d785930436145c3458685107617ec6e7812d1c1e2a3c53a47af87aa088234dc1890b661a6c36884bf0d2605cc8a4817d0b5a1ebc42787e98cde2d22124c2491b6e0a9c41b87e886770cec43f485f9e0e2b7c71e469b805606243d7885f04521a6a564c72b04411a6e14a828f020e0bb42d685b30da61e0c1e4868508f61dcc789869b109a01246084783a0b605f436982ed13c60c240b9884f0f052a365468d291a79217e42f87af24724acc14a485f831211ec11c87a515921ebc0158295051e1dcc9528c390636349c1ec85911ae614bc2b7836f10be32348764d738f5e1dcc14a8049187207746078220991b2d9c2c992ac959311ec11c87a5094611642d092a513221d3490c8b11176a498405390bf05c24dbc2ac9291159128f651e8c8c94f739bc3b88f309413085c11048cb85da0c244f186d31195226e7608adf1c311ebe44d904503121ebc1ba8377079e14dc44d802b03ba08e40e586d11d491ebe44d846f0312168401584bf229216cc18486d10e7e05fc0c08693245e04b433a8823147229ec50483cd1efe1eba504c3d920a608e446ac1cb044d226e09688d485af0b8c44d82d714112c0691b818b23012a4660781dc94ff096c8a28258850f0a1c85e48d598d6235422c822914351a6e34d833702fe0fac35382f8943725ec473897924ca253a48acb5d1d81235623d92af0471190699c8935014e286a1f4cc2912f64dbc4b8420d9faa11ea0c4c20d07d2416c0bd822900560e3454886d323a2062481b82ed09a20a3c0838c3920f61cac1c391a30a5e210c7fd8187104635cc8fb869287d30fa454881890da23f040bf91d11db6012448a838687d32a448e883e9017a0624548820d00563c4c61c864114fe3fec2c89207070e01244338b0087d306a405e81891522083401591d51e2630e4260864107d2088460d8b9b0a5e3f94433838687d347547fd85910926300c1be833707d22e0c46a464198723fda0c4c18909a21b4410690570c821a4c5a4c675030d1906268818908de0e3482b86410e7e2a4461c920723a208340158b490ee6235c02488431cc9415e5488c39041a3fde147824517363eee05e82209e1f4a9411c418983122a440248edb8ee608320c4ca91041a0e34268802b03120bb4369905b051e05ec0838edb0a5e210c7fd81d91836208c8d18693030e2fec8fb4edb8312083411480bd1522474476984c3221a08820c4c0bd031214bc5104d739faa332c5fd4189817a2a448e8820d04c213441a88381122647346b981889ccb3b4c58a81dc9ae713448e680bd098230e46b98fe51c072e6c1104d73987248ca48ac91504712f762c992cb22190b1616284cc95eb2bd47034a938d161a147dd88d695230a541064a7f87761f22106c12d0419245629781d9235d0836106904518d608342d08229122929de12d8259021e415248ac97d122a1b0c4b788e7126a3b6c4bd420d841a14dc51bc0bd1443306c110491383ba1d760e382388443380c94b875c841b13441a885a118d60884106891312cd27f644d8ff714ed244e39f891313f91cfe36884bb0e7d27f605e8a2092271b444898a390d2619cc0d74913897628da106c0bd13fa244c5498a7f1242065c36482e1041a2d7469a4a219faa10145104a37817a06bc510ca2111460aa60578934828b27f45498a8b14fe2a4436481448443259c4b981a909a20bc41108173147208e40e38a3722260aa40c5810c946f0bc4787840920ae0864732422192e628dc0d480bd09a213045ee90dd05e23f54951847b021a4164105822122d52f7605e8bdd17f6102495148ff815623fa5eec5a1038e35ca112c225254104be0268b4d025d2a3e1f9847b2226259a546cbdd1a79296e52d8a8d151e499448852b1838e259a957c967254b071c5fd52a3970611ec728897311464ce40558d4aa53b28dc4b95297840207d46914e039a0a380c0fd8e18a51b4d4477a527b83ae076493d52819bf24d447185261962225fc5da50ff8f4a11ea67ac6a519e942467888966a0534d4c13d827f1c312c7e52a84af163d3d867b0864b0c9a3dba6ddc57914a314dc1c344a7896a129c5284d839b760b326b9c8a320524ce26a6d09103a9342e0ea81dc83132c443e4874d21fe12d46858d4d1b0606246b9513b9b6e213a87fd21901521d3260fc1d917f5304660881dd0ade21a460f509d8ade073c0ee502992fa25ec36089351db74a044a74ed38702335e90981dc863b0c7466b47af9db63b847698ed70832) (ReplayFast.packedGroup 6 0x98459980e5046a076c22b8351066a0c5a22bc18d0d72160c23e8549168a115a599c12f05da42840ed921f239d22ce09782ed0cb622ca176c12d189204bc8f4800904c20bb42c0918518262ecc0228bbf0e421bd40ed92e9062f2ccc0fa8b3685db063435c8b8918921aac0c08fc1170504be78d835105e200240de818105da077404391cf025e31246df84e9116609845888c09062e3e345d24c09831a1ae45c4cb4508a522ce17882ed12cd04be00481bd1e36077404391cf0ba20d441788f87238a304c5d9804517120984459812f18120eac9734b89971249b278dc009037a07742efc04d1e350c5e35581810d7247149008fe1189213945c1412582be10c4021812520960c5a137c5350bbe09ba713c483035d36be6ca8e269b57365413e82651b5610446d7422587d608941f65329842e0772991cdc908423cda960c087070d398676e86491dc1347611a92c09a2b347410282031a29347673082011a3940663b69018a5df1644977531f82a6415298cc517106e036a21ec6af087a413a6becd7d11c133ae36c93a2819b17b406645758c3e15d467548758d9a21d298ac86519354c3e14a828f009a0d9a986c5351a4213ba985cb5324464a2a933d2671af537be6f7876a949b29342274d218b1e3482984c025002a078c06f53078a72485a531c43514c520364068c42a60709f409352ffa5fe200259cc53116714c061b08b5c8f8b14ac01b87c4a5ff3f8c00052fb806a4bde1448b68a5e7012c032836d01114bbe29b83c50b694bb629b91c2a5d714b40ff52e986c21f9a96fc63518c54b3e7da8bf2958b03c456252cb878e3f128dbc531236d49f626684ef22aa209a3fdc02b0d9a15b42bb927c81d31fec07452c98c2e219290ac6a5272115d60158574a36f1a2434185f3236d395e190832309f64852712c61f08f907260e48238843b08e410e81dc9a9700ac41b8238821b04340c94c9d99361a3a35ec6b50d7a0c242c585d297c7409c5f1460d8a5609fc30681ba992332746a54b038c9a192c72b467f853a07520abc1570cfe32440c944a7894e2c0a6cace2508563652712ce25082a36322efc6cf0a621a042d585df187646da963cf51064142a60a590a8919b06f400481b311993cf64548f3ca50b0e2c37e877d2171487e0ec824e983b17bc07e8c1ca33305fc8a451018b224d3a6c7cd8f070d430695f82a30bf2145a64fc24503e115d62ba8c9e901f440440750ad901e42b486050478d9a18842d6904681173e6c04550579e163bf41d98f0698df0ee46375025a392415a6dad0251ec535e67cb80e69aa714bc61f8d9095434a847db444995422d9a13ac275243d01b6224806c9a93484c94281d4999b0d846664d3d9a7a1e62666c353199932768cc8d491aa5295e36884bf0b663a9251eca57147a080464e4165832e02a40b241a1834225e269dc59b03dd33de69d8cf71af134ee6da8d3b02ba3b9a5b2c02b16ca197c3108c9ea58316d42c89168a56f10948cb4ecd913a288a717ce7319be0cd47204b1f87a60f4434b4ab9812a4562512cab905c228ba511c34b08de0d3a4eeca231449153621689dc867f153419f4aa39c5e3b320a1ce431ee208146b7406d80da050a50ec35d1aa9092e012824b173506860d0896a894f129c58f4a0f9546283c1698a1c95470b6c1708aa2a56711ec9918480821b111408641c58a8207124f5c8d70982110c80b4425a56a27aa207c40f084a3d72951c6d10d2135266b88d48a52f21ac1a65263a556452a198c3311c4549861fa8a0aa48f491c7ea4a0b9ece336c7988a0b1c7948de037836f03b948ce9b9885ea44b0dd469752078c3e16cc56b51f7836601bc01751f59e6a337c7208a0b1ed93a7674e81f91c85461629c8fae9b0700ac6c1516b8b9e436a8a8c52f045615b44348c3e917713ec45d51458ce64a0a56bc02b1046430a512cad71449444e67a8456a1db0d5c6e450dda51647241834a1985ba0b8c50c4b2d80722cb285ecc43044e381c98146e98a521ba216bc2d713f941a628384ff0b06342a82bcc4303b93fde1c68ea49eff14dc60d4ca78b761dea59dce3f194e3db2085c19302162cea7a1c39505a9129e26984a716053b6e2a8834e8ff71fec76d89ac8277434c09d4ee5941a226a401cd051ade0a2467942fb90060bea76dc19f11d92e966098b5d17650bbe1778ba495ff2bfc7114ebba4724aca17dc16d0cf60bec6304e898c7a233a5e7cbcf12751bae5bf86ea930b26144d24e6f91b63dea6a6d2251a99399600d8857119d388635881d49b2b10446ca4c5f8d4a47d20f9c949230a253204cc1f31dca026462f4dfb9ec240a44be4d8f91620dfa6c3c6d708ea199a606c5e518192cf607f841b167935ce2c086649a8307640eb8386902730e44094ccb85e2332a59dc09d167534f62e491508ff31b5c93141e785da1fe206dc0db03cd15960718564844b165c1124c07836e301a694c1b51b1d2f662fc8bd8880313fc2004d1f86a2347a664c46f199132d60c18cb48e23065c3884ccb8d9e3d0a634c6a718d132be0d98cae90c706dc66547af8a6a218a395c6cd1bf50c461dc831087d31ebc6a041858312061418d877307d11906909838487d306240c2831b07a6190434d83e9206e08a45a4872b04152d264f1910c87d306240c283c506361a6c11c8fbd0b424b9443f872b1322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4423784750b66479c06b812d04aa045410d922e84ab01b412a86250d351e0e8b28095087e44947de8ecd0701082625f86d10b664b948f3806d041211d42378375013a19d443b8d290f063c648b2906f2472086c70a8c3b14720a548d34783897e0dd404e846f256a02841e6888517090bc633a820c84130824972420d9ac6414c6868b9a841312fc36885b323ce164c0da8c691aa621dc33a8b9b1fa6027207cc5b3119221dc82340d7804a092c3c1406d81ae01b479740d780da035c53280f903b6068e3328dfa81f3035c53280830ee5035e07c85b301ae000c8f3806d0b2606d42d08a410456459488692b517ba093480982d50a2e2c1c0d1855922a23a542a48c1113be2c445da874d1e9a25fc7fe81611acd068e0da859300da08ac5ee80d7221a093428b800301f24ad416a901303de00748b28a4123ce29942d08b6503460f3c38b8a931b1e3d320d1cb65160e290400a81a31706369c68b41a393222c445da874d26de26948e389d281af08ac2c981ef004a035c10680f900da29940da8bdd04b60bc40d1820916910bc6283904712cd083607c81b50b663fcc2c981b5045607bc8868bdd003a009410691b481f3290407c81b51446212c1784a238b2608ac0f642f180da299407c838d03b619940438e5d0456075c95a82f116a64c2c90282d517f6000c4b342f186864a1c7a640f980da29942c9838d1d9e306c52885372516426417880f9186e068c33281dd0456303c3f1801d03aa4a1c1a142f184564592036c22b00d90a7e96d8a22813b358c582406d80da021c04e82f0841b385c28b81cf04b50276036859303de076c04e8a65004a479c36692df1c3e4b4c562406da21a19d40368a6521860a7c106806d0b2607bc00e92b522ca0bc452e8abd071a342a55ec59303de027495a90af22ca06d42d98b0707b20da423d9113035e2f7252ecf191d9d2386834825a85e3120414fc06d1d5508360368eab14ca4594036910d13c6164c0f7809d250e0a7c96f81dd039e4ad410685370b660eec451420d8b2606d428b825104190a7e8b2806d256a164c7678f1921f206d42978db7221a19d40f7801d2542479c14f8507255609448b58fd51ee50a7e29781b5108634a46e6854b1ab901b62c981b50d0a1a2c036910d17ba094414f852f14b90a7e8b285932542299403681ef17ba027414f8ef1221a09440128015256a0bc447087b707021a2c3428593036a21ac28b85b30982332494f48e1a2ca164c9508a6500da07bc5ee809d053e3bc43458b86853f0bc40ed8087158a050414f8c6308f91a8667a885708fd01b62c991e703de00540368d7d034a1edc23c847b010e112e2c08ed280db479c2c981ef004a2f7495a84a308b229940da85a10896235c85585b704b6141c35084d114ae4c6c03688e10346413455e898c889702743458593036a1ad431d844b157623840d289ea94cb299404385350b26306c079868d045607bc95a8d0d802a345a572d1e7187617e4571c21b17b9299629a8593036a29948f386810d0e21dc28b85f904562f72532cae30a6a479c60d8c3b14c92b8e29a8c1b23ce086c5ee85f914cb063c0ee449983b217941c6858103b614bc95c8c1b15ca2fec68684990aca392c8c9837f1c763a5c8ff81f71acd126668685e50b0214bc60d8a6515c6160411888a30b0248fc0ec8ae517f6179476784d10a5e343460d824720b234f424c8d4987ea3d7a69ec68d261e082a686c1d915ca16041ba8d0d114609845ad8ee49a1b2fec822847a95cb17942c0852f18362b92573c6d108de3672572c7c904623eea571c0bd247e082a532d0371e5e08e2515c6cd1cca431248dc23104662b9c48d904515ca08a44818a2b17722992515ca2b208a2b942598ae2981313447fd884305a92afe13b8ade83f7343470581fb16152aee2d988231ae9173e2c685ce88a7114c228855106952a8699e8fa48d873a747b84661806e010463f43eb88424bea1a2c3450d861b1455d434595ee1b2c55f40e9833e43cc0744191832238fc28f8e22832314842968f0881bb17241f58fb702fe152406e855103220d1483185c907d60d042a48551264d0d1636b84cd0cc21a0c27340dd9f7a2a8460485c91f6e03741f58341068a0b548318d3d1a924cd427d832707b535262e48fbd05aa3edc0bf8d4920b608e26a4c5c91f7a0fac83183411f6e03746048aa10b6234f67ed847718af277c1054c45921e029c4fc4c13a2da0a52604c5c905aa3edc7de817f181213a481b8238981317241f5834120c611f2550c5c90a0a4ad45504bf78c5a379a5f4c04701e63b1a5d4c4831ccd2e961b28b471f6a1f9a5c4c065046a4cd2448c2651d7101ee7f688911fca01ea50ecc71143a35aa549d28b1526316a59bc52f19123c9c2c14b3384024a3a459c02b1a79183e3588d4888af3f544318bfa80d3310c703806921790a8e84782a285db44cc2e986a883631a9435686b524f904be0978c5703620bb4609841d168a31120d8cbb3025e315c05282ed03622fdc1768c13008a403490e42ed825e0bb45d490a117d10bb6355818105da115c7e086ab03020ddc87b445785da46ec09786ab062e0ddc5c34317831a1ae46248b8314c20db422a42ed801206f40ee818d0d56060435c90a118923f043079031170504be00491e9025e14c417690a10cb6304c5d9852d1166) (ReplayFast.packedGroup 6 0x9ba54fc2cf1aba43e401584bf252a1b4411c821f039617cc411818f0d2918b661e862d153e37724c4c989243130762958c1c9aeb00ac31080629a370ddc91448d586ea13822e5c5cb04710afe0a482be859f35d416745cb8b962352167cd5d21f200ac25f92950da21a5c52b82cf061208e427381cb02fe346c46a92f300e135d687c802b097e4a54368869714ae0c242f282090a9608e478b84e694873fd415f8149148535762d984bf0a721a5a6a9cb01047130f63168de71bba10646ef4be5987a00dc5f24d3d81ba48149b04abb86ee3972004c00915752b9e0048ae68ccf002433340f9801203e2511c009144524060048900836300240d844cf8012133a04fc009013d345e004901885db0024176426f801209ba459c00911652cde0048b369a1b00246f74d0b801249f265ac009236d29360048a4c990b002498641578012055a637c0091aa531a6004923098a7002494b4c49801239ba4f5c00913d512ae00484aa8217002408542c580120b1204cc00901310c1600483048e2f002438b4c3f80123dea24ac00909290ba600482e89073002441c4c3b801248ba34ec0090d3905660048158982300248d04c0d80123852605c0092335300600490e290b7002442d4595801216525fbc00921b52fd600490aa97bb00248754599801216625ecc009222d162e004858a8f3300243cc4bcf801235d25e0c0091c652ede0048c849767002461d4ba3801230fa598c00916612e160048c0082530024094418f8012063a435c00910d52266004889889df002427748dd8012237246dc00911b5236600488d891af002446b48d38012234a468c00911a1232600488c8918f002446345fb801217ea2f9c0090be5230600488c096fb00249344877801221da41dc00910751ade00486b68d53002435445f1801217c2266c0090999064e00481929033052c40c4b6d86ca496a086c009021922fe00481d5117e03d48924aab844a3b12544c36907ad29e651a8aab15f2247c87e8a6890bb10c442e4a59921e2a244fc8a7921fa296258dc781171e163458d4b6594ee391a5afc35f25f12d06538812d1b6506660cc89a2967f186c3118516960725bc155898294fb31ac8f286ea94e32714887896e88db11b44d94a19a20a3bb24e9c4290856377232bc0090cae19442b688db003526169098fc9211d223e1a8888e875b31bc7a583ad1ed108968bf92b5044924261e38ebc9173002480a485d885e377235cc5330ed51ace50c8a7d05c227e2131c27704c609e46c546ab8a723e947c183dc862f217470441818bda108407f8bf4825f2c0c7264009801206f418b81dd030204bc359915d0d720c5c3558fe1097e060445c48c38c92377245cca61205d1ace18b8181025e00240de86b30d56077402591db08ca1a3a3f7c71f0f6203321bcc93d231a252218bc31706f2406c18b8b6d176608143f78c52824305740904379a37604ba18bc12f0a66060490b418d930a274a0c0c12f062e06341ba8c490d720dac22a8180862f0de418b8009037a2edc07981dc86f30c5c8ff812e862f0c5c039901b239e0c5c039857f167d0c5e18b8b408303060445c4317825e0de41bb81810d561ae47f0831683031aac09781811f820dd41bb8b3e83c7078c5e7472f8786230a35fc51f0e5d04be09785a11212029435f8bb2825f04bc0528a710d7e2f02538c207040a2e8a097cbb314e204bc5af820316f924264848b6c8d7f080435f8c0a960b17dc8e6490b8882454a484c12f14e1241e34186890d61199e43b8666920314d4606883309dd1e362208baa8ecb19243c6413b82763eca3b0c36510d91ba622086e88c230c543b086e50eca1ec430884f11e751ba620380251ea505c64828901121224344858171120d18b65fb862d0866106c7bb402d8dd200b2562d0ed18fd132e17e84ca957b3a6c7204a939bb636a46c946618cc2364c01a8c92951f25a40f0894e94cb481c7ef4a5d9fde0a522b0c53f06b21582528d1c309f63cca511c5171046236c34a48c3a0fe1dac00a801721cd10062868400910b00ac98f484b804e4c62416c51f26611f9601c92e88f9b12b485446058c72181219dc02106751e5604390de8b8f04bc41642558da20952124c1db243d066e0cd914681a7021c06940db8b8e036a036c23500d906de0db82488913146c24442f388b242ca03ec2f300f91e0e2988bd8892b125470a441f877a107a2b4c3bd0ad1177674685dc88031454200474988de32d219dc01306751c3625e8a8e8d3b1b3c8c4469b8a921d2230ac12f0c29053e015814e893714d488443e387260b52178d02721a50956339933a82cb032c0a5838b02ca1c343be879507c61a743e640d78af2230a038c06d0b2606d42d980d70d0201c43688e65208a08e20f1c197033223b206bc2090b66164c0da90c500e34b9403885b30b2606d406b8cf508f9045671f849b1c61035e03684bf0fbe1b4403880d70472479c10d84cc81af12fc1784071a5ca01b423a80710d021a6a038c2090b2601c499481ec80e31b4410485b323ce01c41e292b5070221ac69480d7043617ea06bc5b323ce1b441048071078a0e0443583cd014245240bd84bf22563d243f24071897e1f7c036823925ca12fc03682090f060f641b4831b229205fc0be87df036a078c06b802f039201c206bc4bf25ca2a3c8a4817d02f6)) (q (ReplayFast.packedGroup 6 0xac8b48c2f010e0d4411a806d01ca47ec24c927b028a30dc742911918c209845278aa51229293e5278ec898c3469c16b8ec8828b18549878c6b028a3184194816d066a14ac1878f0c990332044db4c4f810e347419b9324969b062448148ff91fe24fa512d045144929962b68a64966336cc13189fc961318d42c592de950b0f347fd4a8186de490a505c9a3139a23c465989c2940f011458448738086010464745ff8a0a13f42c1457d91a6055643b858282232a045428a8313f20e2c2578f46817f375c7ab8cdb1ece22547b540b9809e044405c8d1b017d044607980bf817e013c3a28110817f02f407980bf021a3aaa05fc261021a02fc8f8801101ca4982088c10d017e47c40088111025a02f40728aa318d6313c5054111a3da13fc579840b088a2d340888b84821b47c402780110e8a457c96b80bd01ca08d414a8c6b0afa47d205fc0bd009e21cc05f804f1f9a2eec07a80ef0a063f3c0868155166200bc04b901682ab47c40ee40bf809e281c05e80bf25b642c407780f50126127c0aa85ff021930ee1ae8dd880230da486c8c9118763d6c1b4801099230da42208e5698770da4008832109f60c8c009834d08823b5c1b490fb00220c8427d832300260d3422082071ac92bf68f984fb24092a9629d8aa491231a0434385f31c051b7615f874d176a329c58844e984fe2242067c0cf1a822bf436e80cf09d2069c7978e7123ba05f42f086db005616ac89b865f0b5e21648da8c3b19212bf679786dd1e564b9432f86651f41033e0678afd1e5532464c48c9124a1033e6dd802b0dba0e141c380cf1ce217841e788d70aa208b46658d4d03b9033e06782cf1429033e79790370472033c32fc6d10d1a1382067cf2f25de3ef401586dd030a1b5c74380cf0cbe21ac2c98e4a8dbb4b942f2852f0da2467c60d8ecf1fea1b742728ffd82fe08e40ec86289feb1b448cf85e50b023e827f7d08f089a26127d0c68d031130ee61d85fb1f41160e12485829ca72c445da90b70319148e29585231ca53f962998b1f23d9103e2078f5708263daa7efc249047124260278908812302cc04a80910b9519f633e88d29fa748e47e180de999b409c424448f999a316c5608323064241fc247801709fe4a7a1deccf31b7a0ef46ed4fb58a922ce27d9c6810d0e133259cc24916713e5e1148e209903320449e4f8d84423e0e0368d089ef70dbc59c4f7797f6073c22b42a39faa0d3c2a882a288433d547b284211ba93d4e83d93289e97272401189c68dc7156437187fa9d3b15b456b4b59805616c471a875d107d2556341868909990afe4b28b5912a908ee11d82be920309240ee485990b216ac2d78507120243126bcc40917f63fb2671c5b30b5a362a65ed0451d1a1b645c34c839e2645b2640c11b12d931ee63d9061197a10ac6714c7b98f6320c2088c809867191c0208289023e448438f84f10f6230ca661c4191861166e2cd8864918b4134937898c8bc71a9c35a88db1d9d15fe00e921a8afb25bc2d3897a8ae735e494d4453915238840ee44258d5a18cc629435b98e20d6c6aa418b87e2062c22a42499d3a15cc2bf8cc30afa00ac2128a61133211ac36d8fc109c205f40bf84b90492178c7d283c31072004c00b8fb70a1a102c229446b936611ac4e24425884a09242bf88c5198617945c04425849208b42b9857f198617941909217084a0f7274ec3ab1d39330e66182489e930ee471e40d5806e0352661c57d0afe330c79dc2cf09013cce3c48b92875b010497b406b875a415a033c06700d5202632d8809231632d26f9c09522e121ee0d7887a996f32dc6f94f098c4a18d478492fc9e4f1fb44514f1b888e304278cc94d12760ac449a4f1783ba08b4710484b9d12212a784c58122953bee7ad8e411bb64c0c7854eeda00a228a74ece9d049135667cb8d5881d303240744833805620ca772c745002e2eaa766cfb11b513b1e0158ec6906f083c11788369d8f20cc11c4ec58c36188c4224ebd80961d1275cc5f111713a762bf91f89d37179474d406180c245b274dd18b1d9d3a562d685b10a9231ba746c185090139be64d90c29b230e342978d911a42234a733c4590cca2982726c02b1c8f391c30b85ab12031a044804e478bca326c44c862f0c6241da719c5310be6145a70bc27d01fe106c8ec4e1586d2442a705cc3d0d0217c2701c5350d0e16b443585169bdf016c5c64de786be147c18a4dcd891e0432182c5fb060a41b4221848d099936fe446905e8c2314a43084db188e21b5c446423f8532099411f40a3986e028a2bdc8a10af648fa2cdc59b11a5042e2c58c6280d701ac0e6810a9b5f380c6844dab9b6e2262579caf3080936a68bf8238999b316c560916706452b0662d80111581330e8fd82488ddb1924376880a997f076c5a94b779b5e36ac1328b771b6132e665f8cb906be333265cccb906b60d646614cb999723bea6d3c2e31b65014e04380529b3b08ac4ae4987930e0aac4b94d8b9b722e8a6bec4cd0ce62f726aed2a524a13456237919e99fb345467e4c3d805609ba18bd1330aae288a167c4bf059e16c401583172059235610f8238859f12fc36888d5059e1a54338867517322a7e82983dc859f0b3c25f86d100e2471427048d5953e4a5487c823911aa1abc8cc822691ab0b3c6ae802b097e1b4434a85ad1cca13848e281dd11aa) (ReplayFast.packedGroup 6 0x1a042f986b11c4234a445f83c19b0600746d7429d83ae07640b481cf039a0a74177c5930b5a3eea14ec5cf0366126c46f89e3053a208c2d98537030a02f470082ee853b06cc24d89e311be1b4c2668dcf053a38d429b82a3017a0e04177cc5b12064a4453c429f86be2d1c8b18de682b701248ee8169028a1a2c346827b02b6475414f890305de1e043328305170e34dc26e8a2485df3d3411990450452246c9488a35123e29a457b888b15f10a7e8ea804923ba1a2c342868d1906316c435829f251e4a2c4c4904509010a7e70f8f1322da223a0adc27b0d161a3414f904509920a7c1198049028a09ec8ee868d02b60bbc48192911a6e35bc6a38cf315aa2a720adc53723e629740ad42ef853e08a413d816905de335c62d42ef809247749148ac8853f09ec02491dd02d20514015829f10b21d343e48f4d2432477c93a9250853f012411c827b23ba05a4345868d053e190c3c08c6323be2f544c082c104424ca451d932105de308c3a78e690bde183214fc68d052a259a13dc04923ba05142978249144105a6015868502d216bc2d58daa82d30124346827b030a2cdc14f891302d20124346827b030a304c7898294853f05a40248229098644348ee822082d30514024868d04f6061459b91dd053e411482d817d02d2056e0c28b372052477c096897d252239845a688ff02b637a20b4c1d7266605a46fd429f80921a3413d8185028a1684451834326720a7c0398a3b22ae31ac4be897b126a156c2eb90431cb10a7e024868d04f6061459b891284f7051434586850d1a4b7c2f188a884db0094984825c849b14bc2c1416d8bc2332a0a2c16d049a16cc2d6868500561a2c0a28dcf1c6a0f3c25f85b10d1a11e407c84a5027a314c5a9826d045220dc63b834284db093401581451c6a0f242d880490d161a1411c905b02fa05fc1538f73189109362d985ad0d0a00ac34581451b9e12f42d880490d1a491c5fd8fd502822f2446a81c703b2094489d8d45197a37f20a2c3cf07aa0f2425f84bd0b6216cc2d6804900561a2c342868d028a416c0ca817f02da093407c84a51cce3d847828ed91eca3d146b3827b12fa16247aa81af051d0936114802b0946168422c8e8d197a234c0ed84790ab2076443485b701c20fb48e5829f049a250c4a4826d11f10a7e4a1894b11f609b605384dc82db16c42d985ad009200ac345868d030a160462a4145828a05b2126c6c7245a13620b6c3d5097e16c42d985ad009200ac34690c5030a3a344c48e671acd05162d885b30b5a0124015868b0d0a1a340a280f9094a06120a2c5ad0b6600ac345868510ee145c2ac804903c612fc2d8868d0946168422c8e8d11a616dc462814513ca05b46e09073135d05b633c824d15c505162ac86e312fe1f4c3ad89ad24162522024c02b0d161a34251823500da2904004814508b201242d685b3097e0f543508b8717ea076c0ec8b07186e2ec482a829e809309b411588d70d0a1a2c004814502da2904346804908c20f044c04461846a1a34342868b028a00240b6826d11ae08ac0248a4116120f041a14049852a0a3c3b98f130092077414e8e2087831a143458009028a05b48ef806d044203cc741426d8d0a1a2c004814502da08d4520868d094616dc3c08003068604b44518c6b12fa25ec49a86c1015e0f048d3416d846a14bc95c857c828b1a2c3468145111a3ab4004868500da290411a8665005603e445486630c5e08ac0b68187233e4b320b6c06d0d16128c5b28a7702da467c4c0904d131621f4230416d80da1a34096826d13fa2a3c74041459e5e05b411a800923161a2c46d8a4100da1a340a2416d80122904346816d0a5e3cbc2498bf51bf5124e0368145828a18fc4ef8dfb051e0a740ee80f3041505b60048235148200ac3458685119216d425f816d1b6e0516115814482db0f3c0048a410d161a145fa834312ce2d4c945813d10d648d41a64009846a00240438a410d1a35cc6dd816d0d6a4ae400183d5079e41444b38d41054d05b60438dbb046a033c4c8806d0056168446b822b028a18fc71a863917064b3468e84931db2370402b816c892727c476c416d97061d2c9b789c2828b264411a84a30b422ed45888ab7057d015e2dc85bb1b3a27bc52f908d14d5002602b8351046a29043458685001214bc43b81450932178c469847b08ae08ac36e41458012015c0a2858108f5051625e85ad06de14bc520802b08e61c5c92389668013015c043823500561a2c342868d028a16b42d983cf218a0e0423d886b001208ac6a2414580ae021c11a802b0d1613041c6814523fe14dc9778a15186e12844f58d0c828b08d4268806d00ae4b3422c808714821a342518381028a30dc0b6847b25be0ca60c3829f825a413416b9073179636ca0b6c235088e332446b822b067d0516043838100da015c9668a410d161a3496c81451c3e111c5fa91a705ae41920a2cbbb25b61a1402b868b0d1a11ec3c08c6321aa3cf42c884931709015e043835101ca1a2c34684bf185e1cfc68a81a5028a13ec27f852f0a6e10141c0805725b24c3c63591a712fa0ca433d816d25fe230a0a2c68b1a2a30bc25f8087148201b4015868d0ec61414286859122d2051414f838123fe475461b8c6b052a446445182d7055234da14fc1a5053e015a0a2c68b0d1a290425f87631a2a1cfc28684050b22))) (q (q (ReplayFast.packedGroup 6 0x228c3e482a3141a2d6c94c81c708fe310c4ac8d6105cd039e073823511e208b492740e78492039c2478b4b1b0d039e12487f9138e26cc38189c301ce18d44c189c508ba0f94116895881cf092462082490ff2271c4d9870313860cb411a88f1020608b436c92451c121e1c36a8c5901cd1c0e36c8e6a81cf1c0c07380a7127d1b5636a84711cd6230236cc8291c8d01fe03f81f72351123e23a80ce854722fc36c82490466040c3f7923f13960a8c02587451ec2123c56142a3918a092415188bf07092316081823311461ccc8528294917f02e43f78d088f5b016c8d646d98db60924119822d02061fbc36c80b90bd22d2c70485bf086e228c3e492dd03d91b6636d8249054608d408187ef16963f040be80bd08aa464c5c042a38022040c3f782330546272c4d1923f091f38ec7b1820322390a8e12487ef045a123c909806f002239ac4c282a3226e06ba247c90100963bfa081c48f0b02040c3f786d9193632b236cc61f0207123c2c0848f02060ddc0258da48207123c45f845902061b644eb88c50f5a237c11986350a72427c3a28017046208a40ee909d119a1bac52d48c5891e22fc22c810313ae1fbc118822904660774462801302621d146358a5a918b1b642a981d51c42141448386730cea1f8c1fa8698917f040c36c8665209e1db497a909f0be6232412d801f117d040e08189130e8a006400b86590ca6123c23a8377118a427c29c873d03ba427446488cd8bf244f428b8a23119a165c96649138206231448a909f122638ec6ea827d12dd245641a8ee49227231439e90f51f922282462c581091d040e462805122f63e74081917d0e792316635896e891f47e446290a51b122314852801108e245748fc8c9b1226123c4d94913a3f2429464d87ef1a7d242e6b28e39040a3d6a462d1f911892326375896e918b429433248bf9f2e0772447c6b103b9222e23780ce90d324fc05388f08fdf1fbc29b822d0ed647b400a8ac8908330ec6e447ef8a6e131c42087ef127e3a3c14348418a6e21043f7868d064235cc7d04841a3a2004455d802b0a6e134497782cb108205a48fd8bd503ba0a7439e4841908214dc1c692b917ee18cc0158d21190a4bbc26891d11bda31ac55182951515210629b832125de14dc3f7802b0022134416583751576077414e875d0f9120967d090d88fdf1fbc8e880b9127e012414347ef8a6e4bbc95c82d50462168479789a30f3a0b8449f479d939a270c4d1879d1395028e0138025002a210404380a28fcf025421f40df804a025406f47e59cfe2af23e9c27d04ee36ca3c7c64b092d0a7e28f829e8ec70124755475ba51a398a158c9af12f60ac44f4474b86a243723a1d219057e1f245da874d11162c4239fc581070d1cf658189a283a713ec28281d323391cae1348cfe894b1874732403f8dae15dc2f884a4807b00fc022803d1a8d00fe01f8e228e2f3c4c5e346e380de0d2a33ec6cd0c42133233dc8530f0119e61ec814507b5198e2fb8dec8c730a1c49f434b869611cc1a745e38c6a20fa212c36f12150fee3668c43084a233470f406380c60fec939457d8cba19f432a8eea83f72c2c0fd81f5040234aa281c04b25e648a441244a18afa178c281836d06ee46ec76c81d723fe34dc1a88edd1c323b2c2508e5f007a100c5e18ee105163aa2317d097086d178e2e78d370afa140c76f808720de1e3a2e7c0a51a1115f66d9850306da0ddc1a891bb0af9162629c92a7035e0a322beced909423b7470c8ecb04fa010493b4395872a0b2a281d1db2376140c64d804b1f4a13f427d84650e55140e28191db052a31ac8dd8e6112f9140e02591db09eb1dcc09644d98fde047a264c7391f360a6427a800d03890f261e48c6c842716ec0648f9121de084a250c64d1db911863269276800f192c14c82b50e7a1d0c39c86f5000e1f9a145c0510515100e13f864924ed0fb632d83751e7647e21e4c7690dee1f921e0c54915010bbe324861084f715242c1426f924a11049098bef1f7905c6872917f044a1a1c34685b30b5a00ac6d4826b252a416c0bd817d02fe434482a83f107da42242e48db91d8a4bbc1e692e3025a09bc7c2847b13322d4c67b8a3113da05c49328a3284df429c096817b02fa408c11c826b20f60e02135c26b04de1b4c01582290b0215bc434818505de38ca135c26f0a5e156482d817f02fa4114369802b03b216042b781850c0e09ec35a858d10863b1486085f70bf204b49a6847b170609ac92b925512fa100c4bc427b9f6e1644719426f8782416c0bf86d3005609ec1e4865704dd0f26297802b1fee0c2474a83f0878314bc0ec905b02fa2ec40ed86d3005608a413d88691c162d247fb902913c61a4c74a860114b208841e98c4724ba07d467343b18a22140c2da40218026008400f92db16dd0a761188229053a153c2e7429d845207640eb829d24260f0427d84fd0a6a16cc29b81d5003a0e9476980bd18b6246c4818e8507624a446b78d551b0a351a1e0c229053a07640d986d30792416c0ad817b08c2128434085f309261ac47108d29017a0f02250c6d313c61a4c814860112fa24d44b482db1cc1124e2f9818e88c3124c51b43c984520a7490981d903ae1b4c82d817b07921a340a28fa10aa6004c3db8380879306cc1e48461092716b43108fb318a911860d9838d1fee32146a643c9830a) (ReplayFast.packedGroup 6 0x2012029c003179e11ea00dc1410012068400d805323fe2904036812d05ae19d416390c300af28e48d34053846a0684542800900360c2416a91ff148200ac75581410ab20d442d08c4b093216b405a8bd9025a21fc6d9822b00ad006e11a81a1005600240a086870d0221dc75c812d20ce1af4421801b00a602cc3a986d4834305040968a4100123aac4c8806d010e30dc82a814105ae156411a85a11b66068434386811d722f2c70285b726c506860368087186e4154520814100120b5c6d98eab132215642d08235179638141f48a8d26c610cc2dd8d9c80af068411a929d1c0a2f2c02b936286cf00ac35285471c6605ca0a0c58100123aac520814104560d9c30d802b01ae16b409f436786ce00240b9444986a20eec1ec849886cf07642b780031f6605040048eab0a5e021c03682350b8230dc6c18295051e061c224836709a230e4099831b1a4e4b0c8108a748b83000c7d9930e82831d140048eab0a5e021c11a87570d4a04f495f87651812229c0a08b07116211ec2e047658b5a3fcc42747578ade1d14004852f0eab00ac752474580123aac001852f0d0e1a0430d8fb31eee00ac43b8f4108f64a0c5c18e351a911cd63898e0103b91cae1a383490a0e3a4a389c54904991c0e2a3824c8db305cc02492148dab08c44b3413f846a1b743e440d3827e41440698df48d3f041c8bd466794324222081d0671791039e47f80e70205193e1d580bd077518de75f895c8c63429486c82548baf210c469439781720e020d9c087186e414403781b301b2286428687351e220094866825118e60e5a2eace510ba9103e2078e2a8bab38ec66c8f651c5622d47aa45c186fe3f941c242c58b9a0b12106c20d153d16562868f810b2915fe09e883c89ef0c0c779862c89930c4427b87d8894b192472144938d9a1292134c269099104361e8810c88331a1c24943ad88320eb22bdc51d0ec9144e3188666899706b426544018c6e100206fc01501bd074e28581d289d336b47f744af86da2bf2246c5491ef511b6009857e81ab011406a446b8a724a9a19dc01f067511762cc851682cb11d4573409f895e059204dc09b013d105e1a8930a87cb1b3464e432d8056295a173c065246d0b6612282a083e3179c2f085fb081607c460642a38a42121a138c2711bd6371420b8de284e333b42188eee84772bec40041f1891a110c44c41998be63d020b3d2051886093a0b1c4e90e563442081c0a71221039e05788fe818702ac057890c8053086c0f886710999008e01189b30052268c4e280c3139609c415140c3938a030c073893f0206128c25689c904aa16843f7838d1d56039c4e68023136600a44d1893f05c2482c3ab87b30d9223c405e80a7194633142eb85b700e60d741b185590ab607746a189cf03920fea081c0291346039c4e6893f24161d64170810311e205260539008820724fc081814b0b7a2722081c0291346039c4e6893f24161d6438982e103321b444e2904902ce25bc08b810308b2467a081c0030052268c07389cd127e482c3a8874705c21b440618103258a273c15789830c7e13343358675052208ec4ca41038006271c01489a301ce273449f920b0eb21dd43aa87930da22714011919f0b7a11f44e48f4b0f9a260c33588a88047039c4e6802913461b2408186d1127e0b8490587550eb21e4c38987750292069479780871a2a16f42738459138e27244e284a30a26052c01187eb12de2e544c18995014a30dc94341498052268c07389cd127e482c3ac819901861b2447880bd138a029c38982e1110640246b781750866058a081c9cb0206273c07389cd0052268c49f920b0eb21ea444f89c4818700a44d181490c3e271406189cb247e0a8a061c9c50052268c49f82e105b2271c06185bd139233548fe40c38292187c49f89cf01ce273401489a30d920abc4c182e10c46186c47888691106493c50580c3106e071c7db918116b6414a16cc029127e039c0a4861f139e268c157898305b21b4468a8f0e85b300a44d180e7139a482c3ab87b30eaa1f840a4861f139e181c36489b308d6156c327869f0f95052601489a312de0b745a0402981ce273411888f1127e378405e80a7045225642dd91110dfa40748228d37005240fc4e584a303fa4dda081c93f029230bc4e581030c3e25bc4e284b30462268c16f91028207052411889a3029230bc4e58087127e039c41482e102061684268879d1a3a36ec22c908d1389040e49f89a305c2052461789cb0206265433a86cd0d1e128c19690728293040c4ca8675127e1b3407389cd11e20524173848f04aa1a3c5fc89c90946268c0a582d8829324fc30f896f025a29c46d3410382060522196c4591ae50b9e07388f10292265449f86751396273443a90c30b42128c9bb85d50b76156405389591f324b340399328829324fc4e589c50966039c4e6882905b642fc4788b4110b6290445090731345040e247810304aa272449f8c2f11e2052407389cd138a12b482289a305b31b248354103927e187c4b7812d14e20b646d9402981ce2734118822911e237848228959014e272c01490f10b424a4c4ca40e78466040c073857b138a272c4d182a3a11a24fa081c10301ce272c12482a308b2456c81a42a38206039c4e582491346447450685c11ff218d439e4103846a23c407389cb136609244d1846d223a)) (q (ReplayFast.packedGroup 6 0x5f406943e1846a1234187865b0ab208c40ec823508b2000c87c8fb1132211ec5fd8e52861f0f84187865b1672151428585ff196a3aac24043e1861e2ce432d88bb187a151428585ff196a152c7da853107c2076c25b8fb9202210da25bc4b71916120225bc261214a12c41fa8f3119b63c1c1ab9232896344c436884e708fa05f4889919523720a321f0c30f1672196c61e85450a1617fc65a854b1f6a1204822913119f23f7a1dcc6f10de63e6c38e875b177e4a0219ac22905ad0cce3468436861f0d54187852706de0dd405e83e0861f08c4199822b0ade002411a852706f60dbc1ba865b08b214c4303855903b20c3c19a8eab0da216f434184ab16b6000c2668627075e283c83a8dc10b721b0464b43af875e407c80343359f621ad42e290c0861f00240728351131e0ee49288cdf1e1639cc720830f06690cce004852706de0dd419983e18c5e4012199c56f0462149c1b7865b0a620ccc7d886b50b8a0764860917f046a1b721dcc2350b4e2ed2199c56f04620dbc32d84590a62156419988a5077240443a4802b222617dc28b43b9846a14448aa882300061a244c884cd0c7e394a199c5310cb60dd429380090ade01ac3cf9011203e144419983b91e0e0f8423d8c1f24a10f8625b84b112910ee6004837b0a860f846eb83b91bb5150e7c48cde87c30024072835100021bdc37987690e3a0f8429287c31e910f861a88f69086219dc7204333809a2d1438b408b87c2076404585431e6a39041998e728a8714942a18adf04ca07e41128e7c8117022c785474f8eae39046498525137207fa3a2c6c10bb5149e1bd836f06a21d1429385250e9e198418987690dee1d4c3abc7d315bd1d4e6498e310f7a364a3a7c65b06aa14c45ed87e51a123acc04a804d25e208ac91545278e8a0dec1b7837506a2196c2988ef51976388c02d8527171a36f45ed81d901151d161aa837506a23c2c76f8abf1c81150e6498e311bf238443e785430532396c3af408b9976388c7318eaf006e0a64132808b0eb514ee29d89a68e7b00ac2b385f08e5710d456246ed8c3e19d465686bd82b61a4a357c6af07ce2f7c5db46a7879a02f21d6ce3f1ede3d641d68f668caf209c7d9437986f23ac2302c4410e550b364e9932c806700cc59991a882a7054c16645e3819e11d40c245c9879e20922e0c06518a5163633a82d686d73a0c1e9822084f714cc1b5827a89271a0424945718ce219bc98a454f8d9a1fec9c94397872e0e122a3ccb11dba0d9476c447990c24b42200c0f31be50d561aa83e9001215bc200802b167e16b405e440187d20d542b7868d080200ac59f85910891114e5888989176a486426a818c88030fa4015856f06aa14c459f85930b5a47b4110435586aa0fa661e802b0cad0d562c08687117209242c0800904d607640158531108616342fc919d12cd0cee1f991a685d714bc95c8d9085cf3e8459b42d597f60b54153847908fa05f43f842d58c6a11f2165c4fd0a1a164416542c78e9e06841008d30834306846d041f7a08a2ab20d9c29512f906861a88c5b0136064e91491708283461c37640a3826245b204dc1a118b6026c7d680f30146190c3a7814104ee34c20a0c205225e07dc6a3409b8342316c0d980f704620b1c0a087f90dae433c0c982d50ae2026c45487fd16a90b5662d82c701e6068480280228327316c0d9823102822d4c16381d701e603dc1158083034203c42f182d5200a1cf40c9916f1a76133c27782948327316c079819285ab06cc16385bd07450b1e62d80f3034206cc77481928343316c07981a083ef2cd46aa41b3846a0d447d886b50d4e17240d9815b219e028c3c0858b0056338a0d9cc5b01e6089421b414198b603cc0a081a180da064e3a78d2515fe07dc1aa414198b603cc0518b5306a211f40a081931dd210da0c9d2350f91050662d80f31a1e10da051c35109022d4a02bcb811732125a029c18704b1006e10f92128013064c00d80870b6616b400482eb0c4243146c58fb30a9e0772004c231032616b42d980091d56006c043806d0b42264402992c1070a0bac1e283d3063641440518057170605048da81b3211d0506163896700060b5202bc31b080239e2029c0091d5611ec22c8991032616b42d985a10056014c18492c3028206841b4833d0a2e208c1638605025a015a163c235031a2c449b78bb4828311ec0c9801b010e4acc0a0831b1faa2ca414889668283064c00d8087256605040d741a1832616b42d9801b010e0e0488983d320a1014e0048eab08f6064c2d685b300561a0434380530c4a17e47be4193832608d40d0801b010e0e1c34683810a6a1a042c592b909de3aac6fb41a18326021c0368235071a13441d880091d5647fc61b87af07ea2a320c9c23507620024268801b010e064c6dd83850b6a34741c38591045647fc3b58c37002e0774857840b1309064e11a83b100123aac268801b010e064c36687811c3e326c0d08591250637b416386cd0036021c78982e6834308d400d83b10326326c3c0838d010e362c29b83810d9a006c04381a106760b9e115845283430b9c1a54193832608d426880091d5611ec00d8c4f010e04b40d08a4b18420b1e1fa80be83430024755801b010e01b495991ff0441064e0048eab08f6006c036829523a2088404380ef01ea3acc6898192828308d48ff92ef186e) (q (ReplayFast.packedGroup 6 0x8ac29880ad03b22fec5c1802b072a2d6c068413986aa022c02a8f2f045602b40ec813f17f62e0c09c84c109c60e6c1ca849721ae0e7424588708273022c02a8f2f015a0764115813f17f62e0c1aa81391b6a228c5ad839482730d5405681d900aa08ac0458f2f027e2fec5c191ef256e008a02ac13906aa07cc0ed808b00aa0dfc19592e5015a0e7c727405580aa07cc04581db004e14c405682490bfe160c95d83670a920c1c0e9926283e702b413d8055011604e497283550056009c0f9831b1c9e2e0c89992a883e7022c09c92e506aa02b4697818b94c22e0202ac08b02724b941aa802b0a6202b434184bd0d12055402a920106362e04056827b0a621a0c3448155004e022c06b8b830a1a2074836858880ab14c434180ad0d1205541a8813901164b941d581db06fe0cac0c58b8303e6363c02a8f0519b24bac71d41f38a62022c05681d900561a0c344815510ee04e40ed835501a2186c59f837f004e4414422867903e6167a09cc13904c60d549008d0884c714c409c8683015a1a240aa835110ee0d5401581db04920764045837f0656062c1d283bf080a2cfc30d8b8322520c3c7e0817d02fe098c5ad82a1240609842278ed11ded098e2ac8595091a098a227c26116b60a849018ef71df614ec2d28d9518f646ac6d18e62880b00ac068c9671e1245542fc80d0877f022c1aa80d2874b464c069413982720d5404580bd077e008a09cc139015a17fc1a8808b1e5609240ec83a504f62e0c21c8bfb0e9a1f243a18b11096a083c53d43a583b604e405685ff01163cac1bf832b073f2e0c0c5c02b03b602b412481d90ab22fec0c5826281af02b4045853101ae17dc5268b828273008c1aa85d3004e09240568139074a02f43f6827b1d9904e605e835501161fb48cb909f050e04e20c5c249015a022c29882bf06fe17fc95d8cf503150afe2a483370b0507ce8b78fff247244947ef828d03ca101412f8c1f116104e6056808b0e9a307c0ec813903e507b612480ad011614c42ff92bb1072277a013c355004d03468ce82be804f009c012801501a2076c045839f06fe1ae40f68e2d25ca02b4899844f17061382013c0ad049203440ed808b073e0dfc90080150d720f3c01281ed1c5a4b9401390e50ab2138c8698451160e114a271c0ad01160e0a013c01501a2076c045839f06fe1ae401280ad206e07b47168027079e480438a838397062e02013c01501a2076c045839f06fe1ae401385ad0ce24102013c025002a03440ed808b073e0dfc35c81ed1c5a009c2988a4d070512de3f284b1a44234221cfc0ad04920d5429892bb0bfe076c0688027002a022c6968307196a3cac5308db513660f5c04b83de83db19cc84940d1815a14c42a480d1004e0e7c0ec85170bf246740f682bf967e259a068c1ed015a0924195801d011615644588c1f096208ac797818d176a0afc0688b10896302b4124801d1162307c0f6832b0ab2098e0c69219176a16e45ce877d0f8e12dc2ed86c9136107b629880ad004e152413d83550452098c25881ec89c3125c04a8b8089631f9404a8d0f16c2008a0f6c5170bea17e490881ed0fc9098e056854904520e7c2988583066e022c81b8355015a022c131438386aa02b404590370452098e5c1839a83a708e47a681d3193e2c0209cc4e109c61a9479440ad849215b432885310ab204e42698383046208ac25889910c3e142c410893b134e098c25980ac8a17142c49a893305ba42b2285c87d05c212cc8568d9c896326bc4a5887d0966276a1f6c46713b50e0e09c83830ada0d5432885310ab226a401583ed04c602b425182ec870704e42c0808b137e187c09689db1c0a119c6ea426390a61aa209cc13904c60394822808b0706302c7fe8b4e870700ac9644263a08a15b40ec8651011614c413184b121820e0a258c263208a07642c0808b09620e0e98b83828963302c2988bb10e76060c88c878284c700ac2b683550c32302c3f241398ada07642c086510a62098c5d8873b2182060c09c8c0b2232187c89e4263805615b429886170c3e4b2441189d9025a4b844bc8c0b14fe098c6d9448d8b8a3eda056c95b015910160718fb687db185c41b86a88737125c9108b80872b125c8f18b80861f2e0c3fe840481a702f45c0408b81a6092424684b1061e14c401583950bf20dec1a883ed06aa0eac0454395872a035a069c0d306aa1f92069c0d306aa0c3c258839b07da142c95a83db0cb6488404a915504c23ffc1bd8351049212341d581d90e9e144677d889b0406388a285c50b06aa0c3c1f6851107b6025432d86890a4e45bc45c452786aa0c3c25883ed0a220f6c069850b2472025425f84bd005615bc7ff8249091a196c30d8b3f03ca0a3428ad03d04bd1446285830f097a4502285c39b07da09242468355061e2aac1ef44b18a160d54874865b04921ff401588091672152c2ff848d0a6212c2285cb390cb622ea25bc5b90e890f864398d8c873717dc32d914b06aa00ac187839b244a0f84716839901ae1ff424043e182260424146439b844217dc32d8249091a0d54015830f044a0e6c2ce80a10752414c06b84bd226212021cdc35501a60c3c1f08e2d097a19cc1cd83d7087e0f721f0c249091a08941aa80d3061e005c5d392391a9d034e18790f907c208d4246865b0a621894931915508f614542fb8be72226) (ReplayFast.packedGroup 6 0x5b41a48065045a08d428f93350441147e2f0802b0b2639547a78cf50cd10d262f281dc82db08b4015855502da484a192cc6706920c941274513845a484a288c431115d061610f8c4882cb14dc16786d10a16033c1ba92b909a216d41c6837723a2163c0b2818510c60772285c2cf21b113c638981dc86b73bcc106c4e305260614106835b06fe06321adc20d09c60a4c75485370b5a0d6c4be84b1805643121adc35b00923aac0c2820d09c60a4c321818d08fe3f5436a435b830a086c10691eb09c60a4c754853700560d6c1e785ad218a0b044be9291188a0e6c2ad8e3f1ece3dbc75b8dd90866057460e439b9be2245a1adc18521b1086e2d890d8841b086c271835b030a47ac11091df13c600648f5820c8437138c14981851d520d6c00c82cf0b620e6c01585ad078a477c8f585a11fbe3ef4258821b18de15b4143897d140a27ec50189f713f213a62dc9278896306148f5822087370614258435b830a47ac27182930bca0d6c02481db04622c1c27491b3073513a69cb90c286b717940c291eb09c60a4c754802b09d24e5c75686cd0a2631bc33e888d0b223974073869b1ace0d6c4b644e9830a47ac27182931d52322438188d7050e24d20c2c4e3001213a42788581030913c627480090056138c29b84f1003216b4862818489e3138c149818c89d3138c14985b10bca00640c644e3898e00240158537051a3a3c110859315c6195a270c38509d2077226cc2352452277c9ae820a898f0a3486c802b23d614dc2d6865715c60882258d1eb00da0882255c621264d12361958dd71ed638f47ab852b09b1122e05489f8882710542098ddc88a7367c72244518e564cda227cf2d083a3cda207c05913720dbc73644059ada0c2c80090050fda0eac0218117077e0d4418a8a63192a15a49068d670dd2009c1c043bf861640cc292851f004e3db21dacc811b650e9636686ec873f03343c583fc873b15b4332439b8a6617fc18791b512cd0e666e6840a86ff429400c428ba1ea18d401391a480a3014427a4243805614dc8ea800902560c2426385b10b5a090c5ec8184848747540b9800918c60612095c28b23ae01440958c39020a41746d741018202090a195c23f06ce4754195873286cf3bcc8c2869686bb1f949158d0886570f44684430f8a66152c2c142bf8a36390211fcec11c4602741018f0a813b08fc15f8e8b00da388c7608df301390b3634681d2847f0afc7458037265245947118d4704023b020e1c6b522de17848ba87810b16028434683d8813b08046a34037857e3a2c0da8e23004e3c340e1864304fe092411f852f183600dc0e9809d043619d433e423f9c463c2c1018ec08387076c0e180271e1a08fc28285490a960b3211fc1d91976388c0138f0d0f8a1c6c3bb8f9b057e3a2c11f84fd09fe070c7858e6300b215e4166830f041e08ac0df829705323abc1028d47247241bc14a825a861f0afc74592b503de488477e801d180a351a166ce631976388c3e2871b1f360afc7458ef51856083c258423f9c4632ec0138f0d0b0607641a88e6300b246b20e1ce23004e3c3429582bf1d16164c2f2852f0b6a076413f81451cc6074c04e820f0572076c65d87c500b21c6c38f8f9b0e721ec461581c3047e3bd429e84f11d5e1c4c30992ad06de103a15fcec103ea388a01bc5e51e1a388c02481450d161a140ed82e7197600dc3e2860d0e3e17ac2f687b10bae3c0c2768dbf01ad0ace0048184855701248ee42a1a5be25f2131c297056508f6326912e83f741f47d241d3a2ca3e8a05fcb5703b9006655d80bf03a61edc00c831c83a702fc55d801101721fbc66d8c71076a334484b8a3c817f474405f91fb003238fc7218e39112a364a05fc0bf157602e48fd85370ed600540ee8c0f03f504861d68dd8817f048400c803723a2004486c8351001208f42e881d30ab2006455d91d118d602fc93b86430b91074e6358f371e5a074c5b4423d806e148463587ab0e3a1b945d784eb0c923cda00cc23d0a6e1dac00c80170d9e16ac2f08c69181a19cc5e7423da1b2002429b876b002e098a090c5591576474400880b90a6e0774090876b21b2004c00b8009047a098e2689059111611cc746423d8a6e179c11685e11ef231a43398e208243148411e8bc50f8a1924390871f0e3a1c243d886e5198615ec6e58d570866048211ecddd0a422f1470b8f3903e70d745f241ed80563b14448817083a74c8c796418d8cca04fe7b08e0f12f904e6710802f0096077206bd32d059a3c342168dbc81a3092401387fb228609aa056c59d0c51015649a893b055624da013c055046200ac068835500aa1b4c0459037004e14c40568249045215bc09c813f01ae117415f8b82827f14341a882f50c4a0984684843f017a3ffc91c8399075638b444d89a71df6080c6ca4139805614c4068856f10460154114835506a21b4c0458027049202b4820905b092e0e545c080d3097a05fc837915910f61f9c1d584ab04c22f5c28840d180aa1b4c0459037049202b429891b30bfe30f40aa905b0cea05f40f6805680ab14c405682490116156402a822b1e5e03442ff8583257630f42a48ecd132204e46e3839a82733d345888e5308ce4942068c139011601547978249015a15642b780d1047a259c5da92510e9a2c4459f800316ea3d0c0c640d18ade01541aa808b1e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x11046b58a1d142d03c663880f10f563f8c3b040ed9a8e471407691db2376359c6aa835108c235aa07bd1d90a4203c60138d6a81d303ec07f8bab1ac902a639783c31aca429475e841506a231c46b38bf300223552041c0a9227d00be0a780e912ae024c4e0802f05ca26846e1880f1326020c49e864d21fa19b488e88ef137616f44de402f9e9a091482e8183005e0a32049c0e9137d020e4d089bf02de264a017c0e91e9a05840418ce901e201345c280f501de024c7598105108e15fc01786b50c7a07344248ccd07c60b640ac40f18442020c0b0814f1e9a3e0c07780f5157233342e3408382c2020c07880f7099d05860a780e90471053e7a681c716b608ac49e89a113821b1407488ef1106032c68389b48283255c1a18f4d038e30547a692a509a6277c88e89a081d308d407488ef014e24f209ac47f13be2e02074c249003203a411686db0bd216fc25b40e9846a23bc09a8345137a277c074822d12ad04d61248019026a170c8704135846a26844778f4d254a255c5fd81bd1faa00641788be308b226d46cd82150e6e0e243d48701100e47044de80a5035e04d405589b2826b12e41ee41338966494205bc1c72369024634680230176024405b850b08ca461426380170bf2063c16a8aad04b502de04880bb004616b41aa802b0d021a343438019058e04cc0b880b7006204d422e853d04721f7c0fb8481025a320411f86430d7e376209aca2b08fa12045e784e7106e05f42fb9112816f1a1c34685ad06aa0b1c09980b7224a006401586811e2604d459f861b1c4a07dc3588d4b1fd504d634683550056195c6408db30d661f7c24081c3044104ce7558135155a04b464086b31b6502de2d6835500561a04343801902e2022405b8a2b0c4230fc0ee40b78b5a006401586810d1a1a1c23e8bcf09021f7c273817d222617dc6a54091804616b41aa80bb02660e040408085003200240b8835100561a0434381410122145c59f845d0bf2053c75483351135024600c81710b5a00ac340868d0d0e22ec04883d91f7e02dc5948812816f141c110828d256a092c7448830812322ec340802b0d1a0f3491c86151be602dc8b8849f20aa141c00c8091051a1f7c28a4141847e00241a885ad06aa00ac340868d0032190c30f8a2b19c611cc09681d30a7a2b3c11082390d7e0f344a1866304e104ce00c800902e216b41aa86810d0e470c447835500561a1c00c851708ba2ecc10f81dc8177008c05d868d1e5616b40158681004e0df468b838507a60f14121831b0102138c110849f1d6217e46948b830c760bca05dc68d1e5616b401586810d0e00642d080f91a2e04cc0a08a33017628c451a8a2f145a11a42dc937b032a0be49884141858e11948ed801515220daa099c6810056006434380f90d1a04cc16391eb230a0a1a099c02b0b5a1a0400c868701f2345c34681410266126c7a641419e5629045308f5f1db205840af8d671d763752099c02b00320d0c0019161167d02ee01585ad0d02006434380f91a2e05c47d8813500060d0a016c0a91e3100662d885e70176006401693610b86499c016917f00560b2c2e185af0ce6373c30740bb803200b48bf8e550b620064110802d0b864d8411a80bb02ce093a00cce4d028214d40998019046a00ac2d886cf0b56197c34080bd0bc22f3c26c81330bca05042d88535005a3d420a0c1330bca00b42d785b11ea200640a082350b622de20a0c1330bca19947b0821b005a08d40a0837d007a247c2d88ae901560bea0a0c1410b621fba0a0c02d0266179429b83ab258d04ce00c92ed047e092410d802d0ba206440998373007a07c42f085e703ae1a3418282ef223e3c8c0a08e7520523c52177c191047e0c543b4872320522efc17742fb9aaa35ac68284031add07c6099868d00324bb41b9803d047e092410d8c6b03e22d74177ce3f05de390a0f8cc6b0032075c11692ed06e600f409982490436174417d81f1004a2b221b9c133046a4772099c2351c1a00642f385e10b624bb409983bb0045086e00c802d0436092497682c6843717940168b530a6e0d441938019843600621a7ccc11e7e0d8c77c421b805a09241a8821b18b50d265b68cc706b2337219ec35117fa0cac4208c7e803316c4124833d005a17842f38019070a086a00cc0190be6240483b86810d6104ce6678d7b180604cc0128494867b179401683811c9a08cc7a685e11ef2093a19ccd5518e235ac967882c864b0dc426684470b8100b601685b100220c942e18339049e3de42894339864a170c2d7802d005601941b88249178221645e988b308f90c9601685b100221b3c11a802b064a093c1b9806506e221647718bb7204e319c3428681088228e49284325805a16bc6d68bd3113105b614a81a282cf3a44913402d82ce16c411a80bd0bc20c941a885e5005616bc36788590d3a05b48a7833920ee332c41185eb0bf620ec19e84af051e383c4be80e71ab604bc67d8d71008a00b450d8d7e867b1b3c2f28f1682db178436783250b6208d4847890100ca12bc1a7855111ae35f40b6432582ce00ac19e85e10f3105b6327802282cf16c40b68c430bca059c72e81dc82cf05b46218349064a179c2f085e5049e059c69e85c10aa22fa482788d713322cbc011434989f614dc0b3416d8466179411a915b02da2fec1a480650a3e14d460989668a3f) (ReplayFast.packedGroup 6 0x34140548d5506164c0c7e88d650756403c37487ec81db002c682852d061600f40478d6f04fe121c32592911ace076c63880a91aaa0dbc682808f1ade09fc005852d061600f40548d55090e4a44321871301d902fe6828d6b252202fa078c6af0649023e02d800b0616023c02d800b061614d411082cd1835023e21b92b5200a0f6c011405b80160c2c01e8d05011e359c07b8d5506a6016c679842b0cee1da437b80f117e631c202dc08f1ace002c07b8d5506a6341402d8d6f08523a8a02dc00b01ee3554682852d061600f40808c71004e35ac4e8805a8203083c04780f71aaa075c6b38d1900160d4c6828c2b0ee21ca421c843b0ece359433b9139085235ba07bc08f1ace002c682852d061600f40788c7106c24be467980f70852108c2088d6f1ad235945e68fbd004e35ac1c38ba51c02346207bc00b1ace3414638836125f233cc98088b71d46099468c8d6f1a66071c7c340f1811e359c0ed8d6b01e2075c68c40f180163414326835f061600f45e182771a6d02a61ab87ac811f023c321820f00163414296830b007a02a46aa80f71ad6474c7ee87b518e23e6c0eb80f081ef3554682800b0116076c0ec8d6f18e20bfc5f540f198563462054c08f0c86083c0058d050a5a08ac0548c7101e2022c1e081d90caa19746b78d19046e09fc3e2871f0f621d0401d8a73084a34cc162856481e3023c107822b015208bc005830b251e0774994806f0aaa071c10f834b1f7a10dc2aa8d0500160c2c2c88ba309fe14d46b78ea3085e13741378d68811f083c078822b015231c40058d05011e022c1b781d91ade4aac68c87c500b21c6c7cd81bf052e03dc679843524a103de005830b239a1374928408f841e08ac054822900160c2c6b5928f03ba4ca40e38d231e9a03dc679898f00160c2c9478d6b18e23414296803d03762c4c38d8739020235bc94884dd011e04242208d69080e2c52080cb051f0e35946998101057634da07bcc7100163414296827d0f8613cc56f8721086a10c43b38d6f1ad21a3420240a98016341429681db03ae01947718d6b1a3233cc13e87c30a82049c38d8d651f3611040e08299015103c66aa820f00160c2c11480f101ee0b1c07dc14f0685016e005830b058e35ac6aa8d050a5a00f463883391fba2fcc02d81f30dee07fc13087690756169c33b8d6d0c16463c6b740f780163414296808b03b607646b78c711a3209fc1ab91aa81e31164682835101e2022c1bd81d91ade31c420791ac81e33554005830b1a0a35ac1c081d71a3230ac7cd871b10022e5c7928cf281d310d42948357165a1ef2006ccf3001a09246b7800b06164d446aa836f255647346b284dd184902fe0058d6f0a52011413f880b166a1c6c38f8d550f620dc401d850f0882346413480a9881234ca047c27f085e184203ac68d1a1100ee6b7800b0616359426e8c30801b076468c400b811e33cc03a8d67001635bc682811f100610b438f87b10c9613b2005c0271a0a023c6798d6b015200ec006800a807734140478cf3050634da005c0bf1ada351c0478cf3007601d46b387ab01ee1c6c3908415084e1ddc37a91db221642946b28d6918e2005c1d583c306ca21b47168d5f00162ea205fc08f19e601d46b38d4723be35a413e8427001a03da054cd051ad614846a38539011e33cc01d80751ace0d446848019041a0024326827d090e4484455800d05ea14f468c80f7082a1d746468d6480eb01d4047c08f1a8d01d66a38cf300ea022c8e28d6b18e2341429080a91aaa28746f740a999e601d46a38e15002e1e346b280ff00220eac1b480bf1ada022c6b58d050a424714638803b04fa200470b91e101d21c6c3908d69001601643bb86f5015234646af8e010b0e0e3a05fccf300ea022c6b58d050a42351c8e28c7104fa00340f987071aaa0a1c1b491de80eb34146b78d470a5601d46b280bf21420dd46798803023e1c6c38f87890f62060205fcd471ad602fc07d82610d3e200a05fcd6f01e2351c0b180be80eb351c03a80fb04c2158c40140fb9ade35ac0788d47017f02fc679808f8656090c68440759a8e35bc85083751a5a33cc4018013023e472c38d871f1aaa1b843d8808f081210e403a830f1a3203ec7f340759a8e42841ba8d6f19e6047c38d8d2d002e200c38f87b1011e10242218603035e46ec63880132396355402d87410a6614ac321865d00ea0ad415b80e5052e0bd412f8ff1106e3b1a047d1bb18e20dd469680132396355402d82fd0e7200543f990a1058233cc29581ab1a66083407e85ef04ea35b436f8f21057235a43978d5f0b0e023c2658d231a320c3c111865d0bf6166a07dc351065633cc6b78d4701e235ac6968017023e1c6c3c482890a561c7c3d881811aca03b48fd820d0fee0f140d7860321960a5412e40f186a20cac679811f0e361e246a382890a561c7c3d881811aca156407880fb088228747e392ed1ad903ee08f871f0f620a2429584091a662fb48de40f186a20cac6798d47086635a48ef80ed9f8e35b205fc03b0ab20bec6b78c331ace351c1b4803b0f561c7c3d8871b0f1214842ac81811aca294405f40e99a8e03dc29c803b0f561c6c290855900e606ac5c68de500ea0d4450e910b0642005c3c68d650602106c36f8d69018a051c1e78d6d04061c42006c03b001a03fc0748d6501da31c40788d670116)) (q (ReplayFast.packedGroup 6 0x472400185a724bd012e025809b06a218d495f90270cf60d4404d804b0c6a01dc236855507f501de02681dc80970d44026928b09020d4404d902701b2013477883ef04564564741404980ee021c024823103ae0c2c195804b03b601fc04989811542471414a4093810e076c5fd86351fc21b5c8ed808703b6131203fc077010e058a03bc049061608d403b800902a60cac0068c7f23be336c0ae893c80ef337c6498067840632c2024c23100ce013411580491302112c36a40498456019c026800300ee169c66f800900da3d346508049074a336c7558993137a078425a89ec80ef01341308077047d019e0268067047e098403b8cb10006169c66f800900da290455982e480ef2b7c6494067809a00ac6588067192608fc11a802719c20a145ae8adf08520eac03b8cd900120baa033c231192632c4033823f046a09dc56f83ab00ee2c248c740778406337a033c0672052398415040679f1a03bc07a81dd0456068c16b858d25be019c95187e515722a9c93d847e80cf0b5c07780f5001201b402486b300ce41540ab83091a3e02d45b9406785ae1b6409e88848007000c026c0f31f19000e001800900cd000e0018459045601347c687e5096e03bc04a91e31572019c39f8581070a138402781dd242601bc0f4881e80cf000c0268459262e08d44df83ed13c9000e03387e50012000c03382351f1a054c74189be8007019c3f28077009a197432a856d046a07642c08577004e08c411588db00922fdc58d8ecf000601fc5838bb1131901fe02686550ada08d40ec8581046203d45be80b5107e263203bc0671c763a5c0fa8ed880cf08ac026806d1f0645d4280806709de393a033c06d1c9e08d41158f83244214140778ab922ea03d40da8231009a15f40ee86e300ee019c424828f131901de115804d0d9a154a026c23102ce01fc11a82b1176a01dc0b68093009a0c9c1158437256a06d411a800d04c20394583913b190e17fc8b4902723ea081408a404d846a03cc7e2804f259633a405988510afe211c89d86b50c7a17fc23e8ca9009905b611a8bb50562059c115816d010e01dc0b381dd004e3f946844077846a2ed41588167045601fc03b809302da08ac5fd816f03ba160c2a4818188fa0c1a0b7c1db01e6026c21b92b50f2901de11a8167047e0efc5da8297056209841158351010e05bc0ee8027030201dc64981f915be328495a900a80ef0d4411f80e50072064c6fc8e430792016471d807706de0ee20c9c35101ca2d7435d882f081e10a473a418181ca38ba0b7c23505622ed40b3822b02db07347c687e501ea03bc8f1829b0b8e0a320b3c00900fe08d45da80931f1a01b4004823502a603cc6748e8303b23a6c7f98bb080ff13ec0b3816d001201b429b807f01e614dc03680091d06024a03fc235001a2ed4049809b00fe48d4902416d89fa08ac25b4167845614bc2bc85ff096d058e1188161805e0d0a0acc0f30325054e00491ea828f00ac0238fc302a5049e00c90e082130064704410585862342080c42b053d0116995841d086a374a01dc03b0032040401d8019049208b45a58045167503de1e3823e807708b401d80190fc900ee2ac8019169600ec022c6b7244100ee01d8045040a023a026c349262500ee026803a812f10043f2404d809a364c00c87e5046a41ba026c105022e1564026823f07a2480405c816c809b025c02685d1008604241d580f68213011c00c823506b9025e0848097047d04260828019046a013c1e8835c812f156400c830b02120eac19880970d9e0af2084c5d1009a045c3308489008903de0eb80f6820b041411f8043008a3d2402680450ba21222082c5591c7a041400c8539021217dc41990e0821338f40228235121238dc1d98587009a006407685d11c7216a43df87c10f121b942af832e820b0134022801901da08d42e88e43021208fc4848e370b0e0ecc08285a91c723ccc3df41099c86045c0218c6b099104162c383b3062216a411f87c10dca2ebc5d684eb1c6237e43238b571c75013602280190ab203b470482350ba20d440268105192646a41b1836512120cac71d8e371b26004484393070b0e0eac71e8e430b521efc3c48b931c72110490b84ff1bd904160268351171101361a880a50ab2006470481a1022a38c41ac8e3b017247148438fd8808b0064720803b0032011411f85590edd01162908019046a1744022803b020a3d8c1af92f90c9a376c275804d0f761d9c18983ab06b90416084803b061608d4082824f00ca0dc499a4105803204141b181d719bd041608480450ab200642e881051ee235dc628410980323cd429f830b1c8200ec05285590342011407682350ba208ec6268ddb0756013491587e4820b006401d81050c2a376a082c01900760c2c11a81171df648e43c64101849244ba07bd2e71bf103b629082be817f39043e18dda8153075c6fc408f801a00ee00c8d08801b00340058d050a5a0c2c01e808f1ade09fc0dd871d0dca1c7c3a0805b1ad64a4458c91d3056a359c6aa8297017e335a006c00d03b631c2006c00b1a0a14b4185803d011e35bc13f81bb0e3e1d043d887210ece02a46368d551ace0dbc00682b50076143c68c8299159634ca006c00b1a0a14b4185803d011e35bc13f81bb0e421d9c6368d67015235541b780ed0e363e6c32182af0e2600340058c6d1ace) (q (ReplayFast.packedGroup 6 0x3ef47db81b502fe416a055cae90156043a0d5d1ff00323dfc11041758032057629a8c1b017a0882090cfd702ea45ca08fc0190c2e1a0415e8170806f114401b40cd889e0d5c44440438b660bfc2584029805207aa020ce29224209c2002d0870c0e045c63591bb061647ac02080051ed2010c24685231ece06ac08f80b914a21c6c1e38f311e8e0bf429f858703ae13e406685ef1d69010e020811718d603da002c11718d6010471e8e430866076c71f80050086075c6fc82811c22033407bc6650365033605c9195035e0f1c86540439c7e011c11f80430c2230b40328088808301ec0908117019a00140eb8040819b04842ac91bb01ee0332090c1db0bbe0ce2020c04100f7076c19a4041822e011c02080cd023e1c7c3d880f723763d847b380b908660b541e3824f04e60a540fd807b1d6d03de08b8c6b008e08fc21a8b5d049e076c1638065038641e2066c1db1edd010608b85591ec219247b5804110ba08fc9768d7704063b82020c041022e31ac3d587210ece070c023824f20f2019479b840d051208fa002c00502420cd419888c2800b2a8c635800502ba38f47218e391c7e147406683010bda03fc3ea87db0fae0e7c38487670dca120c2428ad11c6e023c3048e4103ae37e40d685410aba13e42d18585115a03dc801415d800a0eb42908005154631ac0ae8041237e1eaa002caa318d637746eb8dd91ba6364c28e8cc30faa1f743c487230f562e5c00282c1047e0ff485884851ba10ce64618dd8866b129471f433198d60484290864902bb3d747b58b3d02ba0564047427d866209f413c8e1c86631f4c6cc42bf897e02f206ac5d3057d026e50380d507c1024e5e58cd31b6500ae015809a8003000404941478002051a197c0010b950cae01584aa864f000435340b7805602da18dc001073507b600081ec827300ac09c40d38002034a18bc02b09390c56015882a86230004771430f8002178a182c02b08f10b9e00082e685ff00ac24942fb805615c2179c02b0bad0666015819885e300ac59f41038056040a051c00101450bbe015867c81870004061403f805600fa176c0010fcd0bae000850281cf000407342e98002249a172c0011fa50b66015889082e300040b8426b800209aa166c0011f410b2e0008b5880c3000403042c580022622161c00111a90afe0158316857b00ac70142bb8002354a15cc0011d190ade0008920856b00ac33341e38002078a07cc02b01f10abe0158a22854700ac35041b1805606c2150c0010eb90a7e000916c8537000460942998056345a144c001087d0a1601582ec84ff00ac685421d8002087213ac02b1a41072600081c884df00ac823419b8002066a134c02b093d0996015919c831300040c4424f800228ea125c001148d09260159094848b00ac67a424380560ba211dc001120508e60009238846f0004497423580024492118c02b211101f6015807c845f00ac2ee422d80562f3a115c02b1cf5088e0158ba2843700045f842118056219a100c02b10c907e6015856683ef00ac42b41f18002341a0f4c00126710786000921883a700ac42241c58002495a0e1c001245107060008ffe837f000483741bb8056208a05ec001017906d60008238835300040d441a5800223d20d0c00111f5064e000890e830300044734089800202220b7c00111d505b600088f282cf000448e4163800223ba0abc0011209054e0008928827b000449641238002246208ac0011245043e000891e820b000447240f5800223e2079c00111d103be00088fc81cb000447140d9800224c2060c00111d902fe000892a816b000447b40b39732165c77540b1894234e204dc68115ca380a02ec29900ba0712049c1a9118d02361eb8ba107bd021e09683b480ff00ec4df406d804e0772031c20304023542026cd890901012e2238eda8093261c4d3402193ba2b32006d1e30fc90026983823e80070ef421a920c80033e34006806d0322013411581dd010e008402480e500021854379871d004608c4001807f0096169c05f80090d66018c0b0402181360084909408781ea03bc11f83ab016602d404383510136155440691f7021e32ba043c0e50dce0122025c04d00da0774118822b001a000c11a802325b6169c76f8009071a07540258b0902c101fe036800d047e000c02680e521f2008c3b186150b4e376c7b68cdf1c820d8c97f406d9f1a009c814823104561564001806d12d6253c49a85bb018101b6013930e801b00340368fe51f1901b6013800d80da0034110406d82a61f94006c04d03ba06f4118822b00fe000c0ef806d1686021c2dd82110e6e40743d487850ea21f1c006804f01de03d404a92210a0a32bc0c181050dd60a3449a920b12d500360268661046a00340498b91000616ec0468e411eda17649ad827d0545023611a800d000603941028e3f1c6e449c046802307ba128c06c80b124161fd491d40d98df21bec3bb86f302462bb463a4093809a305a043cf8d009a0774115807f009e03bc07a8095244214146578183020a1bac146894e80ff01fc30a808e80a3009c028407f814a3e3203bc3b105d500861a8804b00fe069460f8077009a00848e4407780960d4403b8c1f009a060203fc351009601dc74d85ff009a08ac60f847f13be1d2c00e81ef092d01de011804b06a208d431a92bf027a013460f874b05d6) (ReplayFast.packedGroup 6 0x8fc034802b000e07746138425026201144b94069803e01dc1ad802b047e383c03e83ab266e339c38c842f028a01a204ec01f1c02383c1ad807d03b20b1a03ec00708b200642d089bf03262a1c93f8a8280d3336c79883ab06b638f411f835715bd007e00f807d00d20064187407d803e01f403b806903b21e0464d82ee80fb007c04e8069807e00643408535000e06c434381850831007e00f806d000e00fc1d5837100c314d4048403f8a6a001c00c81b10b15007e1a88007003e00fc1bd8e0f00c20eac03b847512fa02f4073929080c308fc7078adf1c22390c6fc82411c7d00fe0ee80190b020aca00fc00706ea1912003c019000e006c034400780c201f4389801f007e01dc1ad81d900560eac00d83071c1e08fc56f8e111c76390c64980071bf101f601f801b272e01dc75682ee807f018400d8019019e076481b81b5007e4b9474d403fa72e3ab401f859318f218a2030c01b003e063200dc07d206e009c03b8535003e0064055802b0da616b482d817d04523c440308bb30b3205c400d81dc80c314d400f807d206e01dc2d6905b02fa3c44055802b04520654013829900c21a0400c85a11e020af46ff8171197249544ef8a6726f626f2055c07d206e0064340802700ee14d400f86d30b5a416c14c817d04523c4409686eb0156495440d81c512a249944bc40ab845e3514116407d8a6a007c0ba85ad004e0a64055807d03ae09944b340ab8256138a03ec07d004e0e1a03ec12d003e018434086870d1a14d400c807d075616b407c801f0dd60a644be80ab20ba0b5c5988edd0c9a386c76185111dcd02ae0c1909080fb007c37580610d0214d400c8c1b07d202f407382c904160b5c5988edd1a022d7c69a4061a30a131a012c017004a073c41f401f80c2007c12d84ff0a1a141c98e807d1d5a088a03ec07d00ee018400f931d04ae05144f1896680fb018400f825b263a17f48d280ab1fda0b3c03e40ab80321342052c14513c5007e052801f0396018410f82290156143427f822312cd02ae052801f039602ac2d985ad1e01007e03080a50156007c00c81b503aa319428380b6815702ac067810782b63caa052c0a5002e11940308fed020e029412781dd004e0fcc02440a5819e01dc0528d73004e1a043b682ee814b029404ec0190565018603080cf00ee027408a85b30b5a3c040e7885502fa416a08ac061019e01dc28385f90c0609bc0a2812d0c5a469a05bc145031e278a04ec061019e01dc04e8019036a0a8429a85f900da20dc042826d0595027600c80699ae60aca030c061013a069c03440a58a6a45da04ec0610da20292034c09d00d102960b484e480d3018405b8bfb00d243d40b480a4816f197c03040a5881213dc8d34069851609342a58703054e05f4034407d825a0cea034c01916a20e32030c077005601f403083d5079a01a42c98c5d1ac607745fd8251171640a42ea820117a10186030807d805601f403b4069805601dc034807d80da17e40c74069805601a403b83d507a633ac03e81dd25160734052902513c637f2052cdc71c763d9478e8ea31e0901f60348ceb005601dc1ea87130276371c2ea4069805601dc1e683d507a6029400c81b505424a9470381dd00da01a45c58559060e0c0c4df816715d61354577406180ee01841ce826e80c300ac030807d022a08a405b41158b2600640f7801d004a238205bc593213200ac00c81b526524aac0d48cf080fb0184015801900fa06d499487131b8e3ac203ec01904d6068a030c02b00ee006403092ab028a077403e89670452278c632407d8056006403092ab03ba01dc0a282a104a6232a030c07700c2051453b88cb1d32315a030c077003206d42d9814514ee20dc0b98b008057013403b8019022a06d40ed81d700c2381c8bf806500560a6c0d14061803201dc2d9804d022a076c2d681b500fa05140e1815d1736061c03085df06ce0a7c05b8d2700ca220465f814e830f057403b85b3009a006408a81db0b5a06d403e814508020a1c1bc415d8386483c110411580ee16b40e18229241e07bc110410b803205fc071905b0369030e19282c6809b076c02680770b6616b415181c31f66483c8b7822080ef02ac03b81db018605d402640c3815601dc976801906e2030c29a868d017a44041dd8090818701dc04280c320520aac3b981aa818701dc0ed80191cde062203bc0ab003201dc268838d017a030c29783751ff609d417982e70891030e00c815d00ee030c35686a500321344055810b08e64b7c08a81b50d26416c260817b035a06cc80b8b71030d06ce204905f052106b626080bd00321344096889304b214640d5c0e7011d0456114810b25be02ac03b80c30d5a1a9400c84d108b24ca434984a3259a0ca2085c07700320622061c0190216162c0c44077817a01da04ec019054101de04780ab06fe027403b823b061a0ada03bc019015601dc00c80ab06fe07741108033042e246c0da40ab80320e3405e8175015613f42978315011e3d84061893f014e0452055c0190b6a164495c838d017a06ac0ba808f01561994366888d1ae6076c6728347060e08ea055c0bd011e00642da8591035605d40558351059a0eec24c80bd035600642da859102ea023c05582cd071a09d460d83871ec20df4032808504d2129c54640ab803216d42c892b9071a3a6c7b080ab082e)))) (q (q (ReplayFast.packedGroup 6 0x187402d8833106e074c2db84a30c3e190c49a818112f6253c4b881970192020c4bc86c716d621e45dc80d1a6f640e428d8c348107060425f84bb004625dc04190852259024e049861d0c2e016c30f883301a220dc2518935030225ec4bc894f0336428c363912281a3024c30b861d00b620cc0e9861f097e12ec49a818112f625c4011812712ed027e4d280c10046027c4d5409385c6024c16e893a8127116402d86b501a24bf202dc68300b6411436684cd0c66012430f80d3117a0b8c04940d3825612f434184ef0d1a034a095c68300b6416c0ca86cd0c3e04b411990450c3a13340fb863309de22a434684a30092335409588bd026204dc54b92e1268e2a5209bc13712ee0fdc4ba413785b604b47ba8ddf03fa081c10d93051d3e2ee44b481e50c6d04c64f989ff1402280c3c884d6825709e413b82e31b2e024e4a4845b1289016e34186cd0c3e22a402d805505c225aa02dc6830d9a22a430f82e300a9012602d86cd012622a430f80488127187c30e861703a6002c02d86cd2306269c049861f025604b410d8db2825704ac04986170c3a20cc4ed90c902921d62095c0931286185c30e883313b6074c0ab8a1f147e092c0ce90bb0d920bdc65987d1148a1d64517878526ca42e41db80228127024c4a1812b05ba287a095c2e30125049e94280828247185c30e810990661cf409340938c3e25ca02dc61f12e6048c3a387510cea250c30f805b03c6024c4ed8109218d048e4a186730cea19ac30f812d012604246d9899704ce290a049c12d0125042616882df1421016e0fc81088033006402d411f803246ba041c19701050456055857482170cb400f40a5814a2fe207cc165003d0366187801e819f006416640cd80324402065d045003d02fe00c8c1a8177019418840b780320e32055c48f003d0276445801e80fb3c6c266407786a22b02038c26114f9016e038801e80a7082400f404d836e0992021c56b087900ae067801f8032014c00f8077005619d42d685b30086213412281b5009a1802029c04300ee16b400f85b3048a006401581b5009a014c36682b300a6016c02180770b5a16cc00c802b036a1b3400f8245009a21340a2848109ee494202dc0770b6601f402986cd008616b400f8245003200ac0da804d109a0a3c8d88b670e1a0f34162805a80fb010c03b85ad003e16cc1228019005606d4026829480a7010c03b85ad003e16cc1228019005606d4026805280c308fc42f8adf15b64942026c6870d02233c178402b808601dc022804320b605fc03b801904d635d436985b3028a007c3aa82b3213600ac14e81dc808701dc00f8043003206d4005804d000e16cc1a081bb0b9a0bbc16c82b8808701dc00f85ad0b66002c02683411e02010c00380610c2e1202030c077003e002c2d9804d068206ec3698053828a1a4a026c077003e16cc0a2800b003245fc0b881b50da61d54085909a8087002c00383ab003211cc19b8061056500966ac9382804307741148640803f007c03b8019004211ec00381ed0566007c03b810b0032008423d800703da0514184802b07e2310c278402180ee042c2d985ad028a047c2588ad706123e2a00fc01900ee05142d685b30016014c02182b313be11fc76c8f5f003e008433a8b9f09ee2a9458b826b1ec1008600c8077028a16b42d9800b00a6010c15989df08fe3b647af8173004a007c2d086930da6264401082d305c225043a6936f25ba284a021c077008a002a012c077003205142d685b30016014c00f80250086027403e82e1009a02fc06c81530952118a04ec0190086007c58e8a53027a052c83584ad13b5009600c89e5003201dc0a285ad0b66002c029807d004a068203ec0191295014e30f8a65096101163408044804b00644f08077014e002c00f805305b600944ce814513c619d402240258032002c00f81b5155205e4012405380a62c84034c14b095205aa029cb2525364da4586404d814e220c0658b0d10322c3a021c6c50d962c8a012cad915c2048c5638add15a62a6c09b8a26803f009403b80430ce60134005801f072643443498c2102a22eaa026c673008a006486182b2808b16cc1d5861b057a0242021c0430a5e009c0128e9d004e00ac01280190e2609ac0da917f00160a541b3814f08ee0c1a021c0250086011403b83ab0ce616cc3698d750d26120430d82bd0175011603b8007065611fa021c019036a00ac03b85ad0086077410e8c4305420b0c1f8841900160a5408b833d1e99009625e8076803f006434386cd0565002e0229029001602f40d5400b8756011400f81450b6605cc005866f037619d4029802504b9002e0229029003e001c00c85a121861a4c4be86d10da60acc026807d0e6a01a41858faf23d6002c143831b13f627dc2748a0280d308fc1638ce703b21c646bc80cc808b007c2fc8681008a00fc1d58060808b0af401f4037850e27e200fc045208a007c01b80071efa11f201bcea912e6001c02286d70156139c096820d02fa45f43ef80691b62007c5518981013a181401b40ab803e056a01bc1db006d01a63468045000e01a404587f90cb2007c3ef84e702fa45f409684e3013b26041638e0118ce0772034cea9008a007c00c90451efa25f40b082b112e205dc4ba4045803e01141ad823f1d52001c045802b00fa2ff4700806c808b027400f8e0f06b6) (ReplayFast.packedGroup 6 0x324c5678031187208446038e391c223aa43934019803208fc08b8acf0ab20b1c718853f0d7e00d61d580bc803300148ff800f240239040768e3b1c7a109c00c91db1c7a38dc71d835106da38c42b087b50dc200d471c85f7009a10e48a28cd4809b3f9c054403587660fe200cccef000b18540ed8e3f1c86013411f80191c76191c6c9842d0a3a00141b68e310ac21ee43d88034800b013411f91ff0c2a076c72180191c76364c00284a31e56020c73b82ea809b076c71f830b009a0d44944804f80ca45e2026c6151b26390c21a81db1c7e01ec5678c6b0c2100d663584ec801f00648e291ff001e00d40338cde806b003c30a8019260e0d440278e15238a009c8ff80351bb63db479a8edf050607ca01ac04d1b6649c4765400f8c2a00640138e3f01723eac1e38e370b0e013c70a8e31238a324c1e88e3d1b264c1c1a883ab1c32057c13c8aed006a1bc400780fd01fe1ddc1c88e111c4e38e2026c2031eda337c79a827703e5006658f80b88003012400c8001004e4ca43f24035806a04743828bf2800318540248019009a013c85883750172043416783e503ba4ca44088319171e072c088809317ce41e4000844515463572026c351017a0eac635823f15be364c6498e3101d2390a00cc351003e47fc05580bd079a0e041d583d5011614bc3ef8a9903b20064024800b04c216b40268060816744cc89880b281c312fc53840a181c62c443a690bf03c101c6107804880df1a34344868300ea0f2c00e84bd00de21ac038406f8c36188c838401d804e01d4009915511760f2c25e80550d1a049c01d80a112aa00741a6844703150076344868300ea12f40099155024e00ec00e83cb00aa1a34032806f01c204d200ec3a9003a2eda050c3e7216a384a01dc075078600ec1c381270026015405080eb1bee2552050c075097a0f0c01d83cb00aa1a341c38013086e43fc8a0403b824e01d41e583c3097a0154346801300ca0dc492c812b1db200ec11482d7010a221201dc0750796049c34680130d121a0c25e83c324b202848a0916f0f4a17cc6088229007504ae21b91410f4a2e0a093c075079612f4346807180e210da03ac0bd00e9015615f84bf09760c7c199403b8076015207cc03b01f1036601d80d8824700ec4ed411b80760aea029c03b00a5044601d81c8821300ec7c740eb80760cfa071c03b1769037601d81f081ab00ec92540d180760682067c03b12c5032601d89e8817f00ec4f240ad807625ea04dc03b1295026601d89ae812706ec2cf8f00810f02ac0674071844a4502034cc1906ca2e02031c0631a0500b601681e88033006405f405b8916064a02ac5cd01c6071c8c08fbd210207c405680a1210641ec02a857926510156780825104c9012601d81b48087004c366924c8083004c3324037817a023a010c0a700d1006e00986cd0a9e0bec05586bc8027009c021803700824bd401080370c3e010400d805b0e6200dc02092f50d9a01248858013002a005c82782290271012638580430136187c020801b07fe00dc02d929325ea479417a80490c8620d466a8e2916ee121a020c0370c2e1874329809317ee1ffc822817f008249241184041812613bc33880370ca6079c7d9805b00820e84038808c8083010c38586cd0092024c30e865317ee00dc02d8fb32526411433084ef00aa11cc5cf853d0ce2079c30b8643008203543f187e480830d44544836907ea09f40204071a28242c41104055812613bc3388037208a016c3298fb32526079c38580430c3a187c366932710de01c402a808d242e1aaa02ad0a517ba0fd481d8110806f016c01b8f2b0c3a021c0dd805b006e1c2c021861f08ea11c4058806d03a2073c81280551301021e09186170c3a026404384ee81630b3c190409980b63cac01b4087906e06d201bc01f0086016c30e86cd0d2a02c402d801f0d9a1a5433886750c3a0a142e9861f02461c2c021861701aa073c46e86eb010e085c3cd911b002a00dc44381a9013100de88582c7006d02c65e9806c80ab03ac63e834f02be0152043c21d065d01ae3f6863880871874043865301262fdc277806b03ae010a035c087012613bc33986531f66471402d861f0d9a028c058808d1afa01ac75086388163021c04984ef0ce618743298bf71f66471402d86cd01ba070c600815907bd027e1ef8239046a0c12049c61f00b6187430b81d30016174a043c02700b6187c0038083a2664bf202dc6170c3a042402d868d0092187430f8083025a36cc9828edf010e10ac11f8fcd0e59021e30f804900b604b46d9821b0d06185c30e8ed909de11d441b92e124ca3afa041c05b0d06187c3668083099a13bc2f880870a8e4c84058408380b61a3402486170c3a187c0e98837025a021c6d99305010612fc25d8b4106420eba041c0490c3e3afc10d92e108ce499202dc0830126185c30e805b106620dc0e985b70946027c072810502da068416f80c1208a03d40cd84d726f61e8480e81fd16f5027e04186170c3a016c0e98049019212fc25d802301a20b7c08d9045013d034630b861d106e074c35a84a30c3e24cc4a089470efe0e2c49c8ca5042a077c0de8b6520aa060c15340c98126185c30e805b106620dc0e985b70946190c0938949129624cc4a0819f0d8e21e45dc926b01920342093c2e30105034e82d903f02f64532041c0930c2e)) (q (ReplayFast.packedGroup 6 0x34407a802d00461dec00b85bb00320302016c673034a03d400f80e5097a010c39880ef15620302014c0f5003e03940688023017a02bc2d384b51b0100765bd816c803308a408240118006004200bc4b510f900460568181003625e4008881b24ca253c114896b223a0b8478c4011803625e40089265129e08a4957401180364a72005d01d0cea034a003cbff00b201e2001c003229205fc25f92950052001c34b83090016042c00c83f0800f006c001914902f64b9425f82cf00521b448aa88bb000e004433a913120aa00bc91040118da200a400182cf097e006c45d800725ca4a548a4817d002216cc8998035002b08e489e4011803622ec0dd8695005e0122003c3ab07be0f6400585b301220f9c0cc400380521b4400380031e563f04096817d002200540099155149214e4235801d0c4a09242fc8023232e1bac22f8030802b00a400a91a7002a000c00886d11f8205f4014812d226e005c35a803315e606bc22a827b027d005e00a800300221b44014812d226e40dc016803715e606bc46c8c69002e14cc1918385089a133433a851912fa25ac4fa8d5a806f00540148003206e00dc7e48966806f000c014812d08a600545e2845f084100560088003002a0102019c421025a104c7e58dd2802b16048fc40118052000c008812d01ae006c8d340118052000c7959037000e004c00e80bd1dd9000e014812d0066008c0038015047e000c20f80368007005401180070006004403a87ec8023022c008801b005a00a45dd8e2d0f1a39241cb834280070054014812d0066008c00380bd000608fa00ac011005204b400d8023000e003c0478039002a06bc2358af30a3211bc02d4015801e023c014812d005a00cc00380150a723b54485803b16c631fa00ac00f011e00a4096802d0066001c3b580151daa0c7401dc2051bb63dc41f58f5a802b1dac00a8007003600e4007808f005204b40119155226a0e9c2fc912716fe0aa201cc0290da212ec12a84e7117614e4235817b062d00460198023005a0d44186823f01620c8c8fc801109fe005c03b8631081500ce05e8031856e023a016c0bd005a00a409681db00663af40184033805a00147959037005204b4003800503b6010401888a300764012016c1db00523a8401990370082023c01688a280671b440038033097600a40518ea1011e00e40708b90807348f40e180a31d42076c80283bd07460e9c2488c810b8a030a019c7df00523a8400380330d2d00d615289668067004c8528f26800f00d40198029000e1b44065800b03ae012457a8e071f7a45fc339859d01e100d6014803f01b100ce00d86d10052032c01984e702fe002c01a80492562077201ac52f021100ce043815a8053002401a82cf097e0f7c8a4817f25ca4a543688615047200e4019803d0c36188c71282b5005100e636880b2806700cc97282cf097e0f7c30a8239007211bc8a4817f02f61b4482a80470c36188c146825f22660abc84d8be2808f4a5416784bf07be185411c86d1007b490473b868f0526046c8454039835e38b4149403380121ff2018c005006204bc33280331b2615347214033800a38ec018c0051ec22f1407b8005800a00c41d5835100662b7c130812d0fa500ce1bb823e800b00c41d5837106ee0dec1a88033047e0014718803d032214fc35f8335007202a2019c37b1c7d00c61b883770012008c3f283ab212e401404a8fda8053003c1eb80290bee21c43f240298026189401483ab011609841a88009006218540078239047e027c1df8adf070238f46c98e190f1a2ef40924031809200241ef83dd06d2282462f90708053002402480290066188c30d883701161a54266806f0062011402383db06ee022c0ee4047801e08d4172804b008e0e02022c009006b02f468440338c46186c41b808b00361a8c0dd86710396090c23d40298c46012430d8837011600243fe86d100661ab434181bb0cea139c0e5855702fe0da4113808d016600a461c806a80671b4431180490c3620dc045801b00121a542668055097e02f4047803100660b14123884b1ea500ce05e808f001208ac1624031906e241c10b80928013007c822800901b200ac04e85350d1a1a1c340804901f2139c0bf802f008a033408f8fbd24f500be29a800b0b9a09fa004c009020e007a004c0f90012007c822803100361b4401782c7011614bc74d8c890e060554029811b0fd100be00d801f208a00ba018c009003e4114005917f0091002601880090066006c00f9045068500ce019801f0da2006c29a861b0d1a1a04081847d10d6115c03e40338062002400f9045052a02ec0ee8c4308e200ba018c01b0e25002607c801f208a012436880091f7a0f9c193808f003200c40cc810b2052039a018c01f208a002400c80491f7a0c9c2c882f1052a02ec01940198aaa227406e40098036002c39a9223165602ec05b82d905290016004801906e238c4002808b001e064411f83510062075c6fc80350073022c71f853f0d7e0c4c3af86e11f363f9c02e93510872384414b82ad1f0e364c4ea8e3902262eaa00cc0090056025a004c5df03ae37e400280271c7e00246c98acf020238ec02780190c86364c004830b000a011c01c8089049e017c4db84312056120471e85f709be0e62004c009000900e6163808b1f2500c601c8c930102075c6fc8e310072) (q (ReplayFast.packedGroup 5 0xc200bc019002e0bd401080290d8e499489190a309464a4c00d91910032005c010899f21fa2532010c0030092006c4b0802114de25940248021802e134c00f8045126600b4053895f112e00842b982db00e600bc4a9402d897a1cc2014c19f002d00960288027004500260058048800300a40048025000a0dbc000808e801300242e740258006006c23d845908de0094114802c804b11bc239845912860094114803192c200644f386c1002e029c0cd90fd222244544cd86fd003a407481f81df0ef1009600b80a70032499436384b3004a04847cc80c7018a3e7c08c83510452205440b814c805f0024007806d17f100b6499809b002e49944a44029800a00ba005c029001600c401681590067002411e8b80805b00b40148031251600b4014803100664c1c004912f001201a2019c02900163d84018c0290016002401380311702192c0a14031801600a40188027037e008a018c02700121e3c361402d8452002c32180fa8053000c904800b8036002c00180290902298483a8ed88053000c005800f005a00a4614896717f6277c78f40298006003c5ad8028805b003c016801116b61d3417089b0805b0b741718a28801708a400b800312ca0064016823714aa065c87e9111156a002c37e402d805a259400c926508ce00240cf86c72246136c2519293155e0ba4878402d8006006c016402f801e0772016caf1005a2bdc087819f00fe1b1c851912314d208a4087819f00fe1b1c8519123028100b657b84b31469003e001800e802b018c69a400f801e007c684400f805e0074593802d005e185401985f903ae009c0079045003e0ffc00e82f51f5201141d58c9900621f3c3b486ef002a098411c826304bd005600e801480670a343758010805f0024017403199323ea41b18cab1dba3a9c0fa9252801f47fc0178615001e00b490091ff003a08a48f183950d322a4c2138942805f012410b87e4805b1854011402981421d340998b10804731ac14a8010803b000c33a801f208202f433a80a5046a009c0a3822920b605ec2849055257a48844aa81dd0a0a19fa00cc123000602fc00c84b30135006600b8003017e067c091801b01923e9c3d386ff0136005c00180bf033e029c43e9111013208a40674017802e006400184c10051006600d80ef00320304072800301ea2ac40d24019834a034400180f50d8e039400b80b525aa1e843a3814b003a05bc33682db220e006200ec00301ea034407286c7002e02d496a87a30e1e12a40a5819b2092004400d80ef0da61e8480e801f17f2130c303861b0c4603cc3158fe905f2468c2ad822902fe077c0b18105056a007200bc00301ca) (ReplayFast.packedGroup 4 0x68001004e0022000c0050002005c0018007004500060008040801340a4002c003003e00440048351000a01c4000800f004a009c00a802100160e0a007c00f000a0772008c011001100160018013002a002400281d70052004c03880210032006c83d801d1706015a009c013001100a6002802a8047098478c4011822a0042010d2a50041007606d802080372d6c0084019848e004200bc26103d100560f080070e9900060008008802716040028040801b08a400b400ba06602f41d5800f004606fc65b8c991f5201640ff4007800e008c00f80a70016001c0068797002601240008015001e037c0e0401582862e040078cfd1832077401283c90029004e04284f500450036003801f0da62fe434880230c2a10dc1148f94800f001c013800b003e00043f2840105da0e1a003c01f001600045c080a7004e2f840078cfd225e0d4400680490352083c0098d01003206e400d80071831006e13084370092086409487d280330124107912f00661c92009c01305c229b2006c027001e07740058197045201cc00f843703be00045c080130042084c06a400b814e007c0cb800b0042444437e901d001a10dc0ef903f00310036004800b003a003200bc0490006007c00b89490036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33228 : (runProg 6 (evenMask 217) (s33228,get4 s33228 0) p33228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h94 h104 h106 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1093 22),(R Z5110 u78 78),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2125,(R Z6496 u94 94),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R Z7193 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4360,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u28 Z1304 28),Z5542,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6742,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3208 126),(R Z7439 u94 94),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4756 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5807,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7746,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4981 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1867 u104 104),Z6100,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2693 84),Z7032,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3683,Z7846,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4078 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z5142 u78 78),Z1167,Z1167⟩,⟨Z2146,Z6566,Z2146,Z2146⟩,⟨Z3006,(R (R Z7247 u82 82) u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),Z4522,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1388 u92 92),Z5654,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,(R (R Z6786 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7477,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4869 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1759 u106 106),Z5866,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2545 49),Z6936,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5002 u12 12) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R Z6184 u82 82),Z1918,Z1918⟩,⟨Z2753,Z7058,Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4116 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1259,(R Z5170 u78 78),Z1259,Z1259⟩,⟨Z2217,Z6622,Z2217,Z2217⟩,⟨Z3068,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4632,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1471,Z5722,Z1471,Z1471⟩,⟨(R (R Z2396 u78 78) u106 106),Z6844,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u63 Z3269 63),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1808,(R (R Z6002 u40 40) u104 104),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z6991 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,Z7794,Z3585,Z3585⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z5019 u12 12) u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1950 u40 40),(R Z6226 u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2837 127),Z7132,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4178 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1288,Z5460,Z1288,Z1288⟩,⟨Z2247,Z6672,Z2247,Z2247⟩,⟨(R Z3119 u92 92),(R Z7351 u94 94),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z344 79),Z4724,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1514 22),Z5750,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2501 u104 104),(R (R Z6868 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3318,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z4962 u12 12) u76 76),Z691,Z691⟩,⟨Z1833,Z6062,Z1833,Z1833⟩,⟨(R Z2671 u20 20),Z7012,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3633,(R (R Z7824 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z5044 u12 12) u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1977,Z6312,Z1977,Z1977⟩,⟨(R u88 Z2889 88),Z7159,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4024 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5127 u78 78),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2133 u106 106),(R Z6522 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2968,(R Z7198 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R Z189 u76 76),Z4440,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1308,Z5548,Z1308,Z1308⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,⟨(R u126 Z3215 126),(R Z7443 u94 94),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4763 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6912 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z7751 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4985 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z6126 u94 94),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z7036,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4086 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5146 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2150,(R (R Z6576 u40 40) u104 104),Z2150,Z2150⟩,⟨(R u63 Z3024 63),(R Z7253 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z262,Z4558,Z262,Z262⟩,⟨Z1393,Z5660,Z1393,Z1393⟩,⟨Z2352,Z6815,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4891,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1763 u106 106),Z5954,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),Z6942,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R (R Z7769 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5006 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1923,(R Z6196 u82 82),Z1923,Z1923⟩,⟨(R Z2774 u62 62),(R (R Z7075 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1265,(R (R Z5176 u78 78) u106 106),Z1265,Z1265⟩,⟨Z2224,(R (R Z6634 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u28 Z3086 28),(R Z7281 u82 82),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z308 15),Z4640,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1495 u94 94),Z5730,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6851,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7696 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,Z6018,Z1813,Z1813⟩,⟨(R u113 Z2623 113),Z6995,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,(R (R Z7800 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z5024 u12 12) u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1958,Z6256,Z1958,Z1958⟩,⟨(R u127 Z2849 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4320,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1292 28),Z5471,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2254,Z6713,Z2254,Z2254⟩,⟨(R Z3123 u92 92),(R (R Z7363 u40 40) u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4738 u12 12) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5759,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u104 104),Z6876,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3324,(R Z7724 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z695,(R (R Z4967 u12 12) u76 76),Z695,Z695⟩,⟨Z1846,Z6070,Z1846,Z1846⟩,⟨(R u84 Z2680 84),(R (R Z7018 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3641,(R (R Z7828 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1069,(R (R Z5054 u12 12) u76 76),Z1069,Z1069⟩,⟨Z2016,Z6338,Z2016,Z2016⟩,⟨(R Z2906 u104 104),Z7166,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4040,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),(R (R Z5131 u78 78) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,Z6536,Z2138,Z2138⟩,⟨Z2989,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z221 65),Z4462,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5567 u106 106),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2329,(R Z6755 u82 82),Z2329,Z2329⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z7454 u40 40) u104 104),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1733,(R Z5838 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2536 113),(R Z6916 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4991 u12 12) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R (R Z6142 u40 40) u104 104),Z1896,Z1896⟩,⟨(R u113 Z2732 113),(R Z7045 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R (R (R Z4096 u12 12) u76 76) u106 106),Z35,Z35⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5153 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2154,Z6588,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,(R Z4596 u106 106),Z269,Z269⟩,⟨(R u28 Z1407 28),Z5700,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2359,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2359,Z2359⟩,⟨(R u127 Z3255 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4901,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1787,Z5968,Z1787,Z1787⟩,⟨(R u113 Z2569 113),(R Z6960 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R (R Z7778 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5010 u12 12) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R Z6204 u82 82),Z1931,Z1931⟩,⟨(R u126 Z2793 126),Z7102,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1274,(R Z5185 u78 78),Z1274,Z1274⟩,⟨Z2237,(R (R Z6644 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3099,(R Z7286 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4664 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,Z5739,Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6856 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7703 u94 94),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4953 u12 12) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z6999,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z7813,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z953 84),(R (R (R Z5029 u12 12) u76 76) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨Z2859,(R (R Z7145 u40 40) u104 104),Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨Z139,Z4336,Z139,Z139⟩,⟨Z1296,Z5509,Z1296,Z1296⟩,⟨Z2274,(R (R Z6724 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7380 u40 40) u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4742 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5772 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,(R Z7730 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4971 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1853,Z6078,Z1853,Z1853⟩,⟨Z2684,Z7022,Z2684,Z2684⟩,⟨Z3649,(R (R Z7832 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z1074 u86 86),(R Z5099 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2028 u104 104),(R Z6408 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z7171,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4064 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1158 88),(R Z5138 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z6552,Z2142,Z2142⟩,⟨Z2995,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1343 28),Z5581,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2342,(R Z6762 u82 82),Z2342,Z2342⟩,⟨(R u126 (R Z3229 u94 94) 126),(R (R Z7471 u40 40) u104 104),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨Z466,Z4856,Z466,Z466⟩,⟨Z1750,(R Z5848 u106 106),Z1750,Z1750⟩,⟨Z2541,(R (R Z6925 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3467,Z7760,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4997 u12 12) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,Z6168,Z1905,Z1905⟩,⟨(R u113 Z2743 113),(R Z7049 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4106 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5160 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4612,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1447,(R Z5710 u106 106),Z1447,Z1447⟩,⟨Z2376,Z6839,Z2376,Z2376⟩,⟨(R u127 Z3259 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1797,Z5990,Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z6986 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,Z7786,Z3553,Z3553⟩⟩,⟨⟨(R u22 Z881 22),(R (R Z5015 u12 12) u76 76),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1941,(R Z6212 u82 82),Z1941,Z1941⟩,⟨(R u63 Z2814 63),(R Z7127 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4164 u78 78) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,Z5421,Z1283,Z1283⟩,⟨Z2242,(R (R Z6652 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3109,(R Z7296 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z335 79),Z4700,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1506,Z5744,Z1506,Z1506⟩,⟨Z2477,(R (R Z6864 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u127 Z3297 127),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4957 u12 12) u76 76),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1826,Z6042,Z1826,Z1826⟩,⟨Z2647,Z7004,Z2647,Z2647⟩,⟨Z3618,(R (R Z7820 u40 40) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1972 u104 104),Z6292,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7155 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4348,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u28 Z1300 28),Z5522,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6731 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),Z7390,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4747 u12 12) u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5786,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2524 49),Z6899,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7737,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4975 u12 12) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,⟨(R u84 Z2689 84),Z7027,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3665,Z7837,Z3665,Z3665⟩⟩,⟨⟨(R u22 Z1083 22),(R Z5105 u78 78),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2105,Z6426,Z2105,Z2105⟩,⟨(R u113 Z2947 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4010,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1094 22),(R Z5111 u78 78),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2128,(R Z6498 u94 94),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4374,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1305,Z5543,Z1305,Z1305⟩,⟨Z2295,Z6743,Z2295,Z2295⟩,⟨(R u126 Z3209 126),(R Z7440 u94 94),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4758 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5809,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6907 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7748 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4982 u12 12) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1868,(R Z6102 u82 82),Z1868,Z1868⟩,⟨Z2694,Z7033,Z2694,Z2694⟩,⟨Z3684,Z7852,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4080 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1168,(R Z5143 u78 78),Z1168,Z1168⟩,⟨Z2147,Z6568,Z2147,Z2147⟩,⟨(R u126 Z3009 126),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z244,Z4538,Z244,Z244⟩,⟨(R Z1389 u92 92),Z5655,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,Z6788,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7481,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4874,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1760 u106 106),Z5869,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2546 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,Z7765,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5003 u12 12) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1919,(R (R Z6190 u82 82) u94 94),Z1919,Z1919⟩,⟨Z2756,(R (R Z7061 u40 40) u104 104),Z2756,Z2756⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1260,(R (R Z5173 u78 78) u106 106),Z1260,Z1260⟩,⟨Z2218,Z6626,Z2218,Z2218⟩,⟨Z3071,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z300,Z4634,Z300,Z300⟩,⟨Z1490,Z5723,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6845,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7692 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4914 u12 12) u76 76) u78 78) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1809,(R (R Z6004 u40 40) u104 104),Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6992,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3586,(R (R Z7797 u40 40) u104 104),Z3586,Z3586⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5021 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,(R Z6230 u82 82),Z1955,Z1955⟩,⟨(R u127 Z2840 127),Z7133,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4180 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1289 28),Z5461,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2248,Z6688,Z2248,Z2248⟩,⟨(R Z3120 u92 92),(R (R Z7355 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1517 22),(R Z5754 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2502 u104 104),Z6869,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3319,(R Z7721 u94 94),Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R Z4963 u12 12) u76 76),Z692,Z692⟩,⟨Z1834,Z6064,Z1834,Z1834⟩,⟨(R Z2672 u20 20),Z7014,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3635,(R (R Z7825 u40 40) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z1063,(R (R Z5045 u12 12) u76 76),Z1063,Z1063⟩,⟨(R Z2001 u40 40),Z6314,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),Z7160,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4032,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5128 u78 78),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2134 u106 106),(R Z6526 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,(R Z7199 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z200 1),(R Z4444 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1324,(R Z5552 u106 106),Z1324,Z1324⟩,⟨Z2326,(R Z6749 u82 82),Z2326,Z2326⟩,⟨(R u126 Z3217 126),(R (R Z7446 u40 40) u104 104),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4764 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R Z5819 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2533 113),(R Z6913 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R (R Z7752 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4987 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,(R Z6128 u94 94),Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R Z7040 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4088 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5148 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2151,Z6578,Z2151,Z2151⟩,⟨(R u63 Z3025 63),(R Z7254 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u22 Z263 22),Z4568,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u28 Z1395 28),Z5670,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2353,Z6816,Z2353,Z2353⟩,⟨(R u127 Z3252 127),(R Z7583 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4895,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6943,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3527,Z7774,Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5007 u12 12) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,(R Z6198 u82 82),Z1924,Z1924⟩,⟨(R u126 Z2781 126),Z7097,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4142 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1267,(R Z5180 u78 78),Z1267,Z1267⟩,⟨Z2225,(R (R Z6636 u40 40) u104 104),Z2225,Z2225⟩,⟨(R u28 Z3087 28),(R Z7282 u82 82),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4652 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1496 u94 94),(R Z5733 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6852,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,Z6022,Z1814,Z1814⟩,⟨(R u113 Z2624 113),Z6996,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3594,(R (R Z7801 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z5025 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1959,Z6264,Z1959,Z1959⟩,⟨(R u127 Z2850 127),Z7139,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1293,Z5484,Z1293,Z1293⟩,⟨Z2256,(R Z6714 u82 82),Z2256,Z2256⟩,⟨Z3124,Z7368,Z3124,Z3124⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4739 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5761 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6878,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7725 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z696,(R (R Z4968 u12 12) u76 76),Z696,Z696⟩,⟨Z1847,Z6072,Z1847,Z1847⟩,⟨Z2681,(R (R Z7019 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3642,(R (R Z7829 u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5091 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u104 104),Z6342,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z7167,Z2912,Z2912⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),(R Z5134 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,(R (R Z6542 u40 40) u104 104),Z2139,Z2139⟩,⟨(R Z2990 u62 62),(R Z7222 u82 82),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5569 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2330,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2330,Z2330⟩,⟨(R u126 (R Z3226 u94 94) 126),Z7458,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4819 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1735,(R Z5843 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2537 113),Z6917,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,Z7756,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4992 u12 12) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R (R Z6144 u40 40) u104 104),Z1899,Z1899⟩,⟨(R u113 Z2733 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4098 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5154 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2155,Z6590,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R Z7262 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z277,Z4600,Z277,Z277⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5702,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2361,(R Z6834 u94 94),Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z4906 u12 12) u76 76) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1788,Z5970,Z1788,Z1788⟩,⟨(R u113 Z2570 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3538,(R (R Z7779 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5012 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1932,Z1932⟩,⟨(R u126 Z2796 126),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3774⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4156 u78 78),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1277,(R Z5187 u78 78),Z1277,Z1277⟩,⟨Z2238,(R (R Z6646 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3100,(R Z7288 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z328 79),Z4680,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1502 22),Z5740,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2454,Z6860,Z2454,Z2454⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4954 u12 12) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,(R Z6034 u82 82),Z1820,Z1820⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z7815,Z3615,Z3615⟩⟩,⟨⟨Z961,(R (R Z5034 u12 12) u76 76),Z961,Z961⟩,⟨Z1969,Z6276,Z1969,Z1969⟩,⟨(R Z2880 u40 40),(R (R Z7152 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3832⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨Z1297,Z5510,Z1297,Z1297⟩,⟨Z2276,Z6726,Z2276,Z2276⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7381 u40 40) u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4743 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5777,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2516 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,(R Z7731 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨(R u84 Z2686 84),Z7023,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3651,Z7833,Z3651,Z3651⟩⟩,⟨⟨Z1075,(R Z5102 u78 78),Z1075,Z1075⟩,⟨Z2029,Z6410,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7173 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4070 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1159 88),(R Z5139 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,Z6558,Z2143,Z2143⟩,⟨(R u126 Z2998 126),(R (R Z7243 u82 82) u94 94),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z5605,Z1381,Z1381⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z478,Z4859,Z478,Z478⟩,⟨Z1751,(R Z5850 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2542 49),Z6927,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,Z7761,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4998 u12 12) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z6172 u82 82),Z1906,Z1906⟩,⟨(R u113 Z2744 113),(R Z7050 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4108 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R Z5161 u78 78),Z1235,Z1235⟩,⟨Z2191,(R (R Z6604 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4624 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1452,Z5713,Z1452,Z1452⟩,⟨(R u126 Z2377 126),(R (R Z6841 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3260 127),Z7626,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1798,Z5994,Z1798,Z1798⟩,⟨(R Z2593 u82 82),(R Z6987 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3555,Z7788,Z3555,Z3555⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5016 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1942,(R Z6218 u82 82),Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z7128,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4172 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1285,Z5422,Z1285,Z1285⟩,⟨Z2243,Z6656,Z2243,Z2243⟩,⟨Z3111,Z7302,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z340 79),Z4710,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1508 22),Z5745,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2478 u40 40),(R (R Z6865 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3298 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R (R Z4958 u12 12) u76 76),Z688,Z688⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨Z2664,Z7006,Z2664,Z2664⟩,⟨Z3619,(R (R Z7821 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1973 u104 104),Z6298,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7156 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4352,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u28 Z1301 28),(R Z5525 u106 106),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6738,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R Z7412 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,(R (R Z4748 u12 12) u76 76),Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6900,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z7738,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4976 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1864,Z6092,Z1864,Z1864⟩,⟨Z2690,Z7028,Z2690,Z2690⟩,⟨Z3672,Z7839,Z3672,Z3672⟩⟩,⟨⟨(R u22 Z1084 22),(R Z5107 u78 78),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2107,Z6442,Z2107,Z2107⟩,⟨(R u113 Z2952 113),(R Z7186 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 Z1095 22),(R Z5112 u78 78),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2130 u106 106),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,(R Z7196 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z183 84),Z4432,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1306,Z5546,Z1306,Z1306⟩,⟨Z2300,Z6745,Z2300,Z2300⟩,⟨(R u126 Z3211 126),(R Z7441 u94 94),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4761 u78 78) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5812,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R (R Z7749 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4983 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1869 u104 104),(R Z6104 u82 82),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2700,Z7034,Z2700,Z2700⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4082 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1171,(R Z5144 u78 78),Z1171,Z1171⟩,⟨Z2148,Z6572,Z2148,Z2148⟩,⟨(R Z3015 u106 106),(R Z7251 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z247,Z4542,Z247,Z247⟩,⟨(R Z1390 u92 92),(R Z5656 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2349,Z6790,Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z7484,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z484,(R Z4884 u106 106),Z484,Z484⟩,⟨Z1761,Z5890,Z1761,Z1761⟩,⟨(R u49 Z2547 49),Z6940,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7766,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5004 u12 12) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1920,(R (R Z6192 u82 82) u94 94),Z1920,Z1920⟩,⟨Z2765,Z7062,Z2765,Z2765⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4132 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1262,(R (R Z5174 u78 78) u106 106),Z1262,Z1262⟩,⟨Z2219,(R (R Z6630 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u28 Z3080 28),(R Z7278 u82 82),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u15 Z302 15),Z4636,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1491,Z5728,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7694 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R (R (R Z4915 u12 12) u76 76) u78 78),Z618,Z618⟩,⟨Z1810,Z6006,Z1810,Z1810⟩,⟨(R u113 Z2621 113),Z6993,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3587,(R (R Z7798 u40 40) u104 104),Z3587,Z3587⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5022 u12 12) u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1956,(R Z6232 u82 82),Z1956,Z1956⟩,⟨(R u127 Z2846 127),Z7134,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1290 28),Z5464,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2250,Z6702,Z2250,Z2250⟩,⟨(R Z3121 u92 92),Z7356,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z353,(R (R Z4736 u12 12) u76 76),Z353,Z353⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5757,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,Z6873,Z2503,Z2503⟩,⟨Z3320,(R Z7722 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z693,(R (R Z4964 u12 12) u76 76),Z693,Z693⟩,⟨Z1838,Z6066,Z1838,Z1838⟩,⟨(R Z2673 u20 20),(R (R Z7016 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3637,(R (R Z7826 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z1064,(R (R Z5051 u12 12) u76 76),Z1064,Z1064⟩,⟨(R Z2002 u40 40),Z6318,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2898 88),Z7162,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5129 u78 78),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2135,(R Z6532 u94 94),Z2135,Z2135⟩,⟨(R Z2987 u62 62),(R Z7201 u82 82),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u1 Z201 1),Z4456,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z5555,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2327,(R (R Z6753 u82 82) u94 94),Z2327,Z2327⟩,⟨(R u126 Z3220 126),Z7448,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4766 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1723,Z5829,Z1723,Z1723⟩,⟨(R u113 Z2534 113),(R Z6914 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R (R Z7753 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4988 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1874,Z6134,Z1874,Z1874⟩,⟨(R u113 Z2727 113),(R Z7043 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5149 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2152,Z6580,Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R Z7255 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 Z264 22),Z4578,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u28 Z1398 28),(R Z5689 u106 106),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2355,(R Z6829 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7587 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4898,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u49 Z2551 49),Z6944,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,(R (R Z7776 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5008 u12 12) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z6200 u82 82),Z1929,Z1929⟩,⟨(R u126 Z2787 126),(R (R Z7100 u40 40) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1268,(R Z5183 u78 78),Z1268,Z1268⟩,⟨Z2229,(R (R Z6640 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u28 Z3091 28),(R Z7284 u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4656 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1497 u94 94),(R Z5734 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6853,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7700 u94 94),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1815,Z6026,Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6997,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R (R Z7802 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z5026 u12 12) u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1960,(R (R Z6266 u40 40) u104 104),Z1960,Z1960⟩,⟨(R u127 Z2852 127),Z7142,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1294,(R Z5490 u106 106),Z1294,Z1294⟩,⟨Z2259,Z6716,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R (R Z7378 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4740 u12 12) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6881,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7726 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z697,(R (R Z4969 u12 12) u76 76),Z697,Z697⟩,⟨Z1848,(R (R Z6074 u40 40) u104 104),Z1848,Z1848⟩,⟨(R u84 Z2682 84),(R (R Z7020 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3644,(R (R Z7830 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z1071 u86 86),(R Z5092 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2025 u104 104),Z6346,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z7169,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4061 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),(R Z5135 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R (R Z6544 u40 40) u104 104),Z2140,Z2140⟩,⟨(R Z2991 u62 62),(R Z7224 u82 82),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4482,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5573,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2338,(R Z6759 u82 82),Z2338,Z2338⟩,⟨(R u126 (R Z3227 u94 94) 126),Z7459,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨Z455,Z4822,Z455,Z455⟩,⟨Z1736,(R Z5844 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2538 113),(R Z6921 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,Z7758,Z3458,Z3458⟩⟩,⟨⟨Z758,(R (R Z4993 u12 12) u76 76),Z758,Z758⟩,⟨Z1900,Z6158,Z1900,Z1900⟩,⟨(R u113 Z2738 113),(R Z7047 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4100 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5155 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2156,Z6596,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z7263 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z286,Z4604,Z286,Z286⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5703,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2363,(R Z6836 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3257 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R (R (R Z4907 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R Z6982 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3540,(R (R Z7780 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5013 u12 12) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1933,Z1933⟩,⟨(R Z2802 u86 86),(R Z7123 u94 94),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R Z4158 u78 78),Z88,Z88⟩,⟨Z1280,(R Z5188 u78 78),Z1280,Z1280⟩,⟨Z2240,(R (R Z6648 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3105,(R Z7290 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z331 79),Z4684,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1503,Z5741,Z1503,Z1503⟩,⟨(R Z2475 u40 40),Z6861,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),(R Z7711 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4955 u12 12) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,(R Z6036 u82 82),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R (R Z7818 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z969,(R (R (R Z5036 u12 12) u76 76) u106 106),Z969,Z969⟩,⟨Z1970,Z6280,Z1970,Z1970⟩,⟨(R Z2881 u24 24),(R (R Z7153 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4342 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1298,(R Z5514 u106 106),Z1298,Z1298⟩,⟨Z2285,Z6728,Z2285,Z2285⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7382 u40 40) u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4744 u12 12) u76 76) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1606,Z5783,Z1606,Z1606⟩,⟨(R u49 Z2517 49),Z6895,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,(R (R Z7734 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4973 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1858,Z6084,Z1858,Z1858⟩,⟨Z2687,Z7025,Z2687,Z2687⟩,⟨Z3658,Z7835,Z3658,Z3658⟩⟩,⟨⟨(R u22 Z1081 22),(R Z5103 u78 78),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4072 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),(R Z5140 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z6562,Z2144,Z2144⟩,⟨(R u126 Z3002 126),(R (R Z7244 u82 82) u94 94),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4502,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,Z5648,Z1382,Z1382⟩,⟨Z2344,(R Z6782 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4861 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1754,Z5863,Z1754,Z1754⟩,⟨(R u49 Z2543 49),Z6930,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3489,Z7762,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4999 u12 12) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,(R Z6174 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z7051 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4112 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1236,(R Z5163 u78 78),Z1236,Z1236⟩,⟨Z2212,Z6608,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4628,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1468,Z5714,Z1468,Z1468⟩,⟨(R u126 Z2382 126),Z6842,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3261 127),Z7630,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,Z5996,Z1799,Z1799⟩,⟨Z2594,(R Z6988 u94 94),Z2594,Z2594⟩,⟨Z3581,Z7789,Z3581,Z3581⟩⟩,⟨⟨Z917,(R (R Z5017 u12 12) u76 76),Z917,Z917⟩,⟨Z1943,(R Z6220 u82 82),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R Z7130 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4174 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1286,Z5427,Z1286,Z1286⟩,⟨Z2244,Z6660,Z2244,Z2244⟩,⟨Z3114,Z7305,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z341 79),Z4712,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u22 Z1511 22),Z5747,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R Z2479 u40 40),(R (R Z6866 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3300 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,(R (R (R Z4959 u12 12) u76 76) u106 106),Z689,Z689⟩,⟨Z1828,Z6052,Z1828,Z1828⟩,⟨(R Z2669 u20 20),Z7007,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,(R (R Z7822 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R (R Z5040 u12 12) u76 76) u106 106),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z1974 u104 104),(R Z6306 u94 94),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7157 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4354,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u28 Z1302 28),Z5532,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6739,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7416 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4749 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6901 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R (R Z7741 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4977 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1865 u104 104),Z6094,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2691 84),Z7029,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3680,Z7841,Z3680,Z3680⟩⟩,⟨⟨(R u22 Z1085 22),(R (R Z5108 u78 78) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2108,Z6448,Z2108,Z2108⟩,⟨(R u113 Z2953 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u22 Z1096 22),(R Z5117 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2131 u106 106),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z7197 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z186 84),Z4436,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1307,Z5547,Z1307,Z1307⟩,⟨Z2318,Z6746,Z2318,Z2318⟩,⟨(R u126 Z3214 126),(R Z7442 u94 94),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4762 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5814,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6911 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R Z7750 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1870 u104 104),Z6108,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2706 49),Z7035,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4084 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R Z5145 u78 78),Z1181,Z1181⟩,⟨Z2149,(R (R Z6574 u40 40) u104 104),Z2149,Z2149⟩,⟨Z3018,(R Z7252 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u22 Z261 22),Z4554,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1392 u92 92),Z5659,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2350,Z6791,Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z7486,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4887 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1762 u106 106),Z5918,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),Z6941,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7767,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1922,(R Z6194 u82 82),Z1922,Z1922⟩,⟨(R u22 Z2769 22),Z7067,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1264,(R (R Z5175 u78 78) u106 106),Z1264,Z1264⟩,⟨Z2223,(R (R Z6632 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3085,(R Z7279 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z305 15),Z4638,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1494 u94 94),Z5729,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6849 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7695 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1812,Z6010,Z1812,Z1812⟩,⟨(R u113 Z2622 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R (R Z7799 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5023 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z6244,Z1957,Z1957⟩,⟨(R u127 Z2847 127),Z7136,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1291 28),Z5465,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2253,Z6710,Z2253,Z2253⟩,⟨(R Z3122 u92 92),Z7361,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4737 u12 12) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5758,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),Z6875,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,(R Z7723 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z694,(R (R Z4966 u12 12) u76 76),Z694,Z694⟩,⟨(R Z1843 u40 40),Z6068,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2678,(R (R Z7017 u40 40) u104 104),Z2678,Z2678⟩,⟨Z3639,(R (R Z7827 u40 40) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1065,(R (R Z5052 u12 12) u76 76),Z1065,Z1065⟩,⟨Z2015,(R (R Z6322 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u88 Z2900 88),Z7163,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4036,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z5130 u78 78),Z1129,Z1129⟩,⟨Z2137,Z6534,Z2137,Z2137⟩,⟨(R Z2988 u62 62),(R (R Z7216 u82 82) u94 94),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z213 1),Z4460,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5556,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2328,(R Z6754 u82 82),Z2328,Z2328⟩,⟨(R u126 Z3224 126),Z7451,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1729,Z5832,Z1729,Z1729⟩,⟨(R u113 Z2535 113),(R Z6915 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4989 u12 12) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R u113 Z2731 113),(R Z7044 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1218 88),(R (R Z5150 u78 78) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2153,Z6584,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z7256 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4592,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u28 Z1401 28),(R Z5691 u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2357,(R Z6830 u94 94),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4899,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1786,(R Z5962 u82 82),Z1786,Z1786⟩,⟨(R u113 Z2568 113),Z6945,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3531,(R (R Z7777 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5009 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R Z6202 u82 82),Z1930,Z1930⟩,⟨(R u126 Z2790 126),Z7101,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4150 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5184 u78 78),Z1273,Z1273⟩,⟨Z2236,(R (R Z6642 u40 40) u104 104),Z2236,Z2236⟩,⟨Z3092,(R Z7285 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z318 15),(R Z4660 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1499,(R Z5736 u106 106),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6854,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7702 u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4952 u12 12) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6998,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z7804,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5027 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1967,(R (R Z6268 u40 40) u104 104),Z1967,Z1967⟩,⟨Z2855,Z7143,Z2855,Z2855⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4334,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1295,Z5504,Z1295,Z1295⟩,⟨Z2273,(R Z6720 u94 94),Z2273,Z2273⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7379 u40 40) u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4741 u12 12) u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6884 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R Z7728 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4970 u12 12) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1852,(R (R Z6076 u40 40) u104 104),Z1852,Z1852⟩,⟨(R u84 Z2683 84),(R (R Z7021 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3645,(R (R Z7831 u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R Z1072 u86 86),(R Z5094 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6406 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z7170,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4063 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1156 88),(R Z5136 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,Z6548,Z2141,Z2141⟩,⟨(R u126 Z2992 126),(R Z7226 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4488 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,Z5577,Z1341,Z1341⟩,⟨Z2339,(R Z6761 u82 82),Z2339,Z2339⟩,⟨(R u126 (R Z3228 u94 94) 126),(R (R Z7469 u40 40) u104 104),(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨Z459,Z4823,Z459,Z459⟩,⟨Z1737,(R Z5845 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2540 113),Z6923,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7759,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z6162,Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R Z7048 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4104 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1228 88),(R (R Z5158 u78 78) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2157,Z6598,Z2157,Z2157⟩,⟨(R u127 Z3056 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4608,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5705,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2366,(R Z6837 u94 94),Z2366,Z2366⟩,⟨(R u127 Z3258 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1796,(R Z5986 u94 94),Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R (R Z7781 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R Z6210 u82 82),Z1934,Z1934⟩,⟨Z2806,(R Z7126 u94 94),Z2806,Z2806⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4160 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1282,(R Z5190 u78 78),Z1282,Z1282⟩,⟨Z2241,(R (R Z6650 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3108,(R Z7291 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z334 79),Z4696,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1505 22),Z5743,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2476 u40 40),(R (R Z6863 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4956 u12 12) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨Z2645,Z7003,Z2645,Z2645⟩,⟨Z3617,(R (R Z7819 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1971 u104 104),Z6288,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7154 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3843⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4344 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u28 Z1299 28),Z5521,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2289 u106 106),Z6729,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3162 127),Z7387,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4746 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1630 u24 24),Z5784,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z6896,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7736,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4974 u12 12) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1859,Z6088,Z1859,Z1859⟩,⟨(R u84 Z2688 84),Z7026,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3661,Z7836,Z3661,Z3661⟩⟩,⟨⟨(R u22 Z1082 22),(R Z5104 u78 78),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2084,(R (R Z6422 u40 40) u104 104),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z7179 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4076 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),(R (R Z5141 u78 78) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,⟨(R u126 Z3004 126),(R (R Z7245 u82 82) u94 94),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z238 65),Z4514,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,Z5653,Z1383,Z1383⟩,⟨Z2345,Z6784,Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7474,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4866,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1757,Z5864,Z1757,Z1757⟩,⟨(R u49 Z2544 49),(R Z6935 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,Z7763,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5000 u12 12) u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R Z6182 u82 82),Z1913,Z1913⟩,⟨Z2750,(R Z7052 u82 82),Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4114 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1257,(R (R Z5165 u78 78) u106 106),Z1257,Z1257⟩,⟨Z2214,Z6618,Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4630,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1470,Z5715,Z1470,Z1470⟩,⟨(R u126 Z2388 126),Z6843,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3263 127),(R Z7688 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,Z5998,Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z6989 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3582,Z7791,Z3582,Z3582⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5018 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1944,(R Z6222 u82 82),Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z7131,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4176 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1287,Z5456,Z1287,Z1287⟩,⟨Z2245,Z6666,Z2245,Z2245⟩,⟨Z3118,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z343 79),Z4716,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1512,Z5748,Z1512,Z1512⟩,⟨Z2493,(R (R Z6867 u40 40) u104 104),Z2493,Z2493⟩,⟨Z3317,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4961 u12 12) u76 76),Z690,Z690⟩,⟨Z1832,(R Z6058 u94 94),Z1832,Z1832⟩,⟨(R Z2670 u20 20),(R (R Z7009 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3632,(R (R Z7823 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1023,(R (R Z5043 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z6310,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2886,Z7158,Z2886,Z2886⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4356,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u28 Z1303 28),(R Z5535 u106 106),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R Z2293 u76 76),(R (R Z6741 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3166 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4754 u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6904 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7744,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4980 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1866 u104 104),Z6096,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2692 84),Z7030,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3682,Z7845,Z3682,Z3682⟩⟩,⟨⟨(R u22 Z1086 22),(R Z5109 u78 78),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2122,(R Z6494 u94 94),Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R Z7192 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33228 ok33228)
